/-
Classes of a group pulled up to the nerve of a categorical group.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.PullbackFunctoriality

/-!
# Inflation from the group of isomorphism classes

A homomorphism `χ` from the isomorphism classes of a categorical group `K` to a group `Q` sends the
consecutive edges of a simplex of the nerve to elements of `Q`, so that an inhomogeneous cochain of
`Q` gives a cochain of the nerve.

* `FurtherTheory.FourthInvariant.inflatedCochain χ f`: that cochain, with
  `FurtherTheory.FourthInvariant.coboundary_inflatedCochain`: it respects coboundaries.
* `FurtherTheory.FourthInvariant.kInvariantPullback_inflatedCocycle`: along a monoidal functor `L`
  from a group the class comes back as the pullback along the homomorphism `χ ∘ L` of groups.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open CategoryTheory MonoidalCategory groupCohomology

universe w v u t

section Homogeneous

variable {Q : Type*} [Group Q]

/-- The consecutive quotients of a sequence of group elements. -/
def quotients {n : ℕ} (P : Fin (n + 1) → Q) (i : Fin n) : Q :=
  (P i.castSucc)⁻¹ * P i.succ

theorem quotients_partialProd {n : ℕ} (g : Fin n → Q) : quotients (Fin.partialProd g) = g :=
  funext fun i => Fin.partialProd_right_inv g i

theorem quotients_mul_left {n : ℕ} (q : Q) (P : Fin (n + 1) → Q) :
    quotients (fun i => q * P i) = quotients P :=
  funext fun i => by simp only [quotients]; group

theorem mul_partialProd_quotients {n : ℕ} (P : Fin (n + 1) → Q) :
    (fun i => P 0 * Fin.partialProd (quotients P) i) = P := by
  funext i
  induction i using Fin.induction with
  | zero => rw [Fin.partialProd_zero, mul_one]
  | succ i ih => rw [Fin.partialProd_succ, ← mul_assoc, ih, quotients, mul_inv_cancel_left]

end Homogeneous

section Edges

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]

/-- The classes of the edges of a simplex multiply along its triangles. -/
theorem classOfEdge_mul {M : Type*} [Monoid M] (χ : Skeleton K →* M) {ι : Type} [Preorder ι]
    (x : Simplex K ι) {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
    χ (toSkeleton (x.edge i j p)) * χ (toSkeleton (x.edge j l q)) =
      χ (toSkeleton (x.edge i l (p.trans q))) := by
  have := IsGroupoid.all_isIso (x.triangle p q)
  rw [← map_mul, ← Skeleton.toSkeleton_tensorObj]
  exact congrArg χ (congr_toSkeleton_of_iso (asIso (x.triangle p q)))

variable {Q : Type*} [Group Q] (χ : Skeleton K →* Q)

/-- The classes of the consecutive edges of a simplex. -/
def edgeClasses {n : ℕ} (x : Simplex K (Fin (n + 1))) (i : Fin n) : Q :=
  χ (toSkeleton (x.edge i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).le))

/-- They are the quotients of the classes of the edges from the first vertex. -/
theorem edgeClasses_pullback {n m : ℕ} (x : Simplex K (Fin (n + 1))) (f : Fin (m + 1) →o Fin (n + 1)) :
    edgeClasses χ (x.pullback f) =
      quotients ((fun j => χ (toSkeleton (x.edge 0 j (Fin.zero_le j)))) ∘ f) :=
  funext fun i => by
    rw [quotients, eq_inv_mul_iff_mul_eq]
    exact classOfEdge_mul χ x _ _

attribute [local instance] isCategoricalGroup_discrete in
/-- They are the values of a homomorphism on the image of a simplex of `BG`. -/
theorem edgeClasses_map {χ} {G : Type*} [Group G] {L : MonoidalFunctor (Discrete G) K}
    {φ : G →* Q} (hφ : ∀ g, χ (toSkeleton (L.obj ⟨g⟩)) = φ g) {n : ℕ} (g : Fin n → G) :
    edgeClasses χ (Simplex.map L (discreteSimplex (Fin.partialProd g))) = φ ∘ g :=
  funext fun i => (hφ _).trans (congrArg φ (Fin.partialProd_right_inv g i))

end Edges

variable {A : Type w} [AddCommGroup A] {Q : Type (max w t)} [Group Q]

/-- The differential of an inhomogeneous cochain with trivial coefficients at the quotients of a
sequence is the alternating sum over the sequences with one element left out. -/
theorem d_apply_quotients {n : ℕ} (f : (Fin n → Q) → trivialModule.{w, t} A Q)
    (P : Fin (n + 2) → Q) :
    (inhomogeneousCochains.d (trivialModule.{w, t} A Q) n f (quotients P)).down =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (f (quotients (P ∘ i.succAbove))).down := by
  have h₀ : (fun i : Fin n => quotients P i.succ) = quotients (P ∘ (0 : Fin (n + 2)).succAbove) :=
    funext fun i => by simp only [quotients, Function.comp_apply, Fin.zero_succAbove]; rfl
  have hj (j : Fin (n + 1)) :
      j.contractNth (· * ·) (quotients P) = quotients (P ∘ j.succ.succAbove) := by
    rw [← quotients_partialProd (j.contractNth (· * ·) (quotients P)), Fin.partialProd_contractNth,
      ← quotients_mul_left (P 0)]
    exact congrArg (fun R : Fin (n + 2) → Q => quotients (R ∘ j.succ.succAbove))
      (mul_partialProd_quotients P)
  erw [inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_succ (f := fun i : Fin (n + 2) =>
    (-1 : ℤ) ^ (i : ℕ) • (f (quotients (P ∘ i.succAbove))).down)]
  simp only [h₀, hj, Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
  refine ULift.add_down.trans (congrArg₂ (· + ·) rfl ?_)
  exact map_sum (AddEquiv.ulift (α := A)) _ _

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]
  (χ : Skeleton K →* Q)

/-- The cochain of the nerve that an inhomogeneous cochain of `Q` gives: its value at the classes of
the consecutive edges. -/
def inflatedCochain {n : ℕ} (f : (Fin n → Q) → trivialModule.{w, t} A Q) : Cochain K A n :=
  fun x => (f (edgeClasses χ x)).down

/-- It respects coboundaries. -/
theorem coboundary_inflatedCochain {n : ℕ} (f : (Fin n → Q) → trivialModule.{w, t} A Q) :
    coboundary K A n (inflatedCochain.{w, v, u, t} χ f) =
      inflatedCochain.{w, v, u, t} χ
        (inhomogeneousCochains.d (trivialModule.{w, t} A Q) n f) := by
  funext x
  have h := edgeClasses_pullback χ (n := n + 1) x OrderHom.id
  refine Eq.trans ?_ (congrArg (fun g =>
    (inhomogeneousCochains.d (trivialModule.{w, t} A Q) n f g).down) h).symm
  refine Eq.trans ?_ (d_apply_quotients.{w, t} f _).symm
  change ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    inflatedCochain.{w, v, u, t} χ f ((classifyingSSet K).δ i x) = _
  exact Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
    (congrArg (fun g => (f g).down)
      (edgeClasses_pullback χ (n := n + 1) x (SimplexCategory.δ i).toOrderHom))

/-- The cocycle of the nerve that a cocycle of `Q` gives. -/
def inflatedCocycle {n : ℕ} (z : cocycles (trivialModule.{w, t} A Q) n) :
    (coboundary K A n).ker :=
  ⟨inflatedCochain.{w, v, u, t} χ (iCocycles _ n z), by
    rw [AddMonoidHom.mem_ker, coboundary_inflatedCochain, TrivialCup.d_iCocycles]
    rfl⟩

/-- **Classes of the group of isomorphism classes pull back along the homomorphism of groups.** -/
theorem kInvariantPullback_inflatedCocycle {K : Type u} [Category.{max v u} K] [MonoidalCategory K]
    [IsCategoricalGroup K] {G : Type (max w t)} [Group G] (L : MonoidalFunctor (Discrete G) K)
    {χ : Skeleton K →* Q} {φ : G →* Q} (hφ : ∀ g, χ (toSkeleton (L.obj ⟨g⟩)) = φ g) {n : ℕ}
    (z : cocycles (trivialModule.{w, t} A Q) n) :
    kInvariantPullback.{w, v, u, t} L (classifyingCohomology.mk (inflatedCocycle χ z)) =
      map φ (𝟙 (trivialModule.{w, t} A G)) n (π _ n z) :=
  π_cocyclesMk_eq_map.{w, t} φ _ (funext fun g => congrArg (iCocycles _ n z) (edgeClasses_map hφ g))

end FurtherTheory.FourthInvariant

end
