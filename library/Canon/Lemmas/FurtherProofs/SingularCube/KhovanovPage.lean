/-
The Khovanov complex as the first page of a cube of resolutions.
-/
import Canon.InstantonFloer.ResolutionCube
import Canon.Khovanov.Homology
import Canon.Khovanov.Reduced
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.FurtherProofs.SingularCube.VertexSigns

/-!
# The Khovanov complex as the first page of a cube of resolutions

At each vertex of the cube of resolutions let a group be given whose elements are the functions on
the labellings of the circles.  If the maps of the edges are those of Khovanov's Frobenius algebra
for the mirror image of the diagram, then their sum with Kronheimer and Mrowka's signs is
Khovanov's differential, up to signs of the vertices.

## Main definitions

* `FurtherProofs.SingularCube.mirrorState`: the states of the mirror image.
* `FurtherProofs.SingularCube.edgeMap`: the maps of the edges without signs.

## Main results

* `FurtherProofs.SingularCube.exists_cubeDifferential_eq`: the comparison.
* `FurtherProofs.SingularCube.exists_cubeDifferential_eq_reduced`: the reduced case.
-/

open Diagram KhovanovB SingularInstanton

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : PD}

/-- The state of the mirror image at a vertex of the cube of resolutions: the two smoothings of a
crossing are exchanged. -/
def mirrorState (v : Fin P.numCrossings → Fin 2) : P.mirror.State := fun c => v c = 0

theorem mirrorState_bijective : Function.Bijective (mirrorState (P := P)) := by
  refine ⟨fun v w h => funext fun c => ?_, fun s => ⟨fun c => if s c then 0 else 1, ?_⟩⟩
  · have h1 : decide (v c = 0) = decide (w c = 0) := congrFun h c
    generalize v c = a at *
    generalize w c = b at *
    revert a b
    decide
  · funext c
    show decide ((if s c then (0 : Fin 2) else 1) = 0) = s c
    cases s c <;> rfl

/-- The enhanced state with the given labels. -/
def enhance (z : Σ v : Fin P.numCrossings → Fin 2, (P.mirror.Circle (mirrorState v) → Bool)) :
    EnhancedState P.mirror := ⟨mirrorState z.1, z.2⟩

theorem enhance_bijective : Function.Bijective (enhance (P := P)) := by
  constructor
  · rintro ⟨v, x⟩ ⟨w, y⟩ h
    have h1 : v = w := mirrorState_bijective.1 (congrArg EnhancedState.state h)
    subst h1
    simpa [enhance] using h
  · rintro ⟨s, x⟩
    obtain ⟨v, rfl⟩ := mirrorState_bijective.2 s
    exact ⟨⟨v, x⟩, rfl⟩

/-- The sign of an edge of the cube of the mirror image. -/
theorem edgeSign_mirrorState (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings) :
    edgeSign (D := P.mirror) (mirrorState (Function.update u i 1)) i =
      (-1) ^ (∑ k ∈ Finset.Iio i, (1 - (u k : ℕ))) := by
  refine congrArg (HPow.hPow (-1 : ℤ)) ?_
  show (Finset.univ.filter fun k : Fin P.numCrossings =>
    k < i ∧ decide (Function.update u i 1 k = 0) = true).card = _
  rw [Finset.card_filter, ← Finset.sum_filter_add_sum_filter_not _ (· < i),
    Finset.sum_eq_zero (s := Finset.univ.filter (¬ · < i)) fun k hk => by
      rw [if_neg fun h => (Finset.mem_filter.1 hk).2 h.1], add_zero]
  refine Finset.sum_congr (by ext; simp) fun k hk => ?_
  have hk' : k < i := Finset.mem_Iio.1 hk
  rw [Function.update_of_ne hk'.ne]
  simp only [hk', true_and, decide_eq_true_eq]
  generalize u k = a
  revert a
  decide

/-- The map of an edge in Khovanov's cube of the mirror image, without its sign. -/
def edgeMap (v u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings)
    (g : (P.mirror.Circle (mirrorState v) → Bool) → ℤ)
    (y : P.mirror.Circle (mirrorState u) → Bool) : ℤ :=
  ∑ x, g x * edgeIncidence mulCoeff comulCoeff P.mirror i (enhance ⟨v, x⟩) (enhance ⟨u, y⟩)

/-- The map of an edge of the cube is zero between other vertices. -/
theorem edgeIncidence_enhance_eq_zero {v u : Fin P.numCrossings → Fin 2} {i : Fin P.numCrossings}
    (h : ¬(u i = 0 ∧ v = Function.update u i 1)) (x : P.mirror.Circle (mirrorState v) → Bool)
    (y : P.mirror.Circle (mirrorState u) → Bool) :
    edgeIncidence mulCoeff comulCoeff P.mirror i (enhance ⟨v, x⟩) (enhance ⟨u, y⟩) = 0 := by
  refine if_neg fun ⟨h1, h2, _⟩ => h ?_
  replace h1 : decide (v i = 0) = false := h1
  replace h2 (k : Fin P.numCrossings) : decide (u k = 0) =
      Function.update (fun c => decide (v c = 0)) i true k := congrFun h2 k
  have h3 : u i = 0 := by simpa using h2 i
  refine ⟨h3, funext fun k => ?_⟩
  rcases eq_or_ne k i with rfl | hk
  · rw [Function.update_self]
    revert h1
    generalize v k = a
    revert a
    decide
  · have h4 := h2 k
    rw [Function.update_of_ne hk] at h4 ⊢
    revert h4
    generalize v k = a
    generalize u k = b
    revert a b
    decide

/-- The entries of Khovanov's differential between two vertices of the cube. -/
theorem incidence_enhance (v u : Fin P.numCrossings → Fin 2)
    (x : P.mirror.Circle (mirrorState v) → Bool) (y : P.mirror.Circle (mirrorState u) → Bool) :
    incidence P.mirror (enhance ⟨v, x⟩) (enhance ⟨u, y⟩) =
      ∑ i, (-1) ^ (∑ k ∈ Finset.Iio i, (1 - (u k : ℕ))) *
        edgeIncidence mulCoeff comulCoeff P.mirror i (enhance ⟨v, x⟩) (enhance ⟨u, y⟩) := by
  rw [incidence, cubeIncidence]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : u i = 0 ∧ v = Function.update u i 1
  · obtain ⟨-, rfl⟩ := h
    exact congrArg (· * _) (edgeSign_mirrorState u i)
  · rw [edgeIncidence_enhance_eq_zero (P := P) h x y, mul_zero, mul_zero]

section Cube

variable {N : ℕ} {M : (Fin N → Fin 2) → Type} [∀ v, AddCommGroup (M v)]

/-- The differential of a cube at a vertex. -/
theorem cubeDifferential_apply
    (f : ∀ (u : Fin N → Fin 2) (i : Fin N), u i = 0 → M (Function.update u i 1) →+ M u)
    (x : DirectSum _ M) (u : Fin N → Fin 2) :
    cubeDifferential M f x u = ∑ i, if h : u i = 0 then
      (-1 : ℤ) ^ (∑ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ)) •
        f u i h (x (Function.update u i 1)) else 0 := by
  rw [cubeDifferential, AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply,
    Finset.sum_eq_single u (fun w _ hw => ?_) (fun h => absurd (Finset.mem_univ u) h),
    AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [AddMonoidHom.smul_apply, DirectSum.smul_apply]
      exact congrArg _ (DirectSum.of_eq_same u _)
    · rfl
  · rw [AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · rw [AddMonoidHom.smul_apply, DirectSum.smul_apply]
      exact (congrArg _ (DirectSum.of_eq_of_ne w u _ hw.symm)).trans (smul_zero _)
    · rfl

/-- **The differential of a cube of free groups**: if the groups are free on `X v` and the maps of
the edges have the matrices `b`, then up to signs of the vertices it has the matrix of their sum
with the usual signs. -/
theorem exists_cubeDifferential_eq_sum {T : Type} [Fintype T] {X : (Fin N → Fin 2) → Type}
    [∀ v, Fintype (X v)] (E : (Σ v, X v) ≃ T) (b : ∀ v u, Fin N → X v → X u → ℤ)
    (hb : ∀ v u i x y, ¬(u i = 0 ∧ v = Function.update u i 1) → b v u i x y = 0)
    (f : ∀ (u : Fin N → Fin 2) (i : Fin N), u i = 0 → M (Function.update u i 1) →+ M u)
    (φ : ∀ v, (X v → ℤ) ≃+ M v)
    (hf : ∀ u i (h : u i = 0) g, f u i h (φ _ g) = φ u fun y => ∑ x, g x * b _ u i x y) :
    ∃ e : DirectSum _ M ≃+ (T → ℤ), ∀ x u y, e (cubeDifferential M f x) (E ⟨u, y⟩) =
      ∑ z : Σ v, X v, e x (E z) *
        ∑ i, (-1) ^ (∑ k ∈ Finset.Iio i, (1 - (u k : ℕ))) * b z.1 u i z.2 y := by
  let c (v : Fin N → Fin 2) : ℤ := (-1) ^ vertexExponent v
  have hc (v : Fin N → Fin 2) (a : ℤ) : c v * (c v * a) = a := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  let a : DirectSum _ M ≃+ ((Σ v, X v) → ℤ) :=
    { toFun := fun x z => c z.1 * (φ z.1).symm (x z.1) z.2
      invFun := fun g => ∑ v, DirectSum.of M v (φ v fun y => c v * g ⟨v, y⟩)
      left_inv := fun x => by
        simp only [hc]
        exact (Finset.sum_congr rfl fun v _ => congrArg _ ((φ v).apply_symm_apply _)).trans
          (DirectSum.sum_univ_of x)
      right_inv := fun g => funext fun ⟨v, y⟩ => by
        dsimp only
        rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single v]
        · erw [DirectSum.of_eq_same, (φ v).symm_apply_apply, hc]
        · exact fun w _ hw => DirectSum.of_eq_of_ne _ _ _ hw.symm
        · exact fun h => absurd (Finset.mem_univ v) h
      map_add' := fun x y => funext fun s => by
        rw [DirectSum.add_apply, map_add, Pi.add_apply, mul_add, Pi.add_apply] }
  let e : DirectSum _ M ≃+ (T → ℤ) :=
    a.trans { E.arrowCongr (Equiv.refl ℤ) with map_add' := fun _ _ => rfl }
  have he (x : DirectSum _ M) (z) : e x (E z) = c z.1 * (φ z.1).symm (x z.1) z.2 :=
    congrArg (a x) (E.symm_apply_apply z)
  refine ⟨e, fun x u y => ?_⟩
  rw [he, Fintype.sum_sigma]
  simp only [he, Finset.mul_sum]
  rw [cubeDifferential_apply, map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Eq.trans ?_ ((Finset.sum_congr rfl fun w _ => Finset.sum_comm).trans Finset.sum_comm).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : u i = 0
  · rw [dif_pos h, Finset.sum_eq_single (Function.update u i 1)]
    · obtain ⟨g, hg⟩ := (φ _).surjective (x (Function.update u i 1))
      have h1 : (φ _).symm (x (Function.update u i 1)) = g := by
        rw [← hg, AddEquiv.symm_apply_apply]
      have h2 : (φ u).symm (f u i h (x (Function.update u i 1))) =
          fun y => ∑ x, g x * b _ u i x y := by
        rw [← hg, hf u i h, AddEquiv.symm_apply_apply]
      have h3 (z) (a : ℤ) : c (Function.update u i 1) *
          (-1) ^ (∑ k ∈ Finset.Iio i, (1 - (u k : ℕ))) * (g z * a) =
          c (Function.update u i 1) * (φ _).symm (x (Function.update u i 1)) z *
            ((-1) ^ (∑ k ∈ Finset.Iio i, (1 - (u k : ℕ))) * a) := by
        rw [h1]
        ring
      rw [map_zsmul, h2, Pi.smul_apply, smul_eq_mul, ← mul_assoc, neg_one_pow_vertexExponent h,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => h3 z _
    · exact fun w _ hw => Finset.sum_eq_zero fun z _ => by
        rw [hb _ _ _ _ _ fun h => hw h.2, mul_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [dif_neg h, map_zero, Pi.zero_apply, mul_zero]
    exact (Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun z _ => by
      rw [hb _ _ _ _ _ fun hw => h hw.1, mul_zero, mul_zero]).symm

end Cube

variable {M : (Fin P.numCrossings → Fin 2) → Type} [∀ v, AddCommGroup (M v)]
  (f : ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 →
    M (Function.update u i 1) →+ M u)

/-- **The first page is the Khovanov complex** of the mirror image if its groups are free on the
labellings of the circles and the maps of the edges multiply and comultiply the labels. -/
theorem exists_cubeDifferential_eq
    (φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v)
    (hf : ∀ u i (h : u i = 0) g, f u i h (φ _ g) = φ u (edgeMap _ u i g)) :
    ∃ e : DirectSum _ M ≃+ (EnhancedState P.mirror → ℤ),
      ∀ x, e (cubeDifferential M f x) = differential ℤ P.mirror (e x) := by
  let E := Equiv.ofBijective _ (enhance_bijective (P := P))
  obtain ⟨e, he⟩ := exists_cubeDifferential_eq_sum E (fun v u i x y =>
    edgeIncidence mulCoeff comulCoeff P.mirror i (enhance ⟨v, x⟩) (enhance ⟨u, y⟩))
    (fun v u i x y h => edgeIncidence_enhance_eq_zero h x y) f φ hf
  refine ⟨e, fun x => funext fun s => ?_⟩
  obtain ⟨⟨u, y⟩, rfl⟩ := E.surjective s
  rw [he, differential_apply, ← E.sum_comp]
  exact Finset.sum_congr rfl fun z _ => congrArg _
    ((incidence_enhance z.1 u z.2 y).symm.trans (Int.cast_id).symm)

/-- The labellings of the circles at a vertex in which the marked circle has the label `1`. -/
abbrev ReducedLabelling (p : P.mirror.Edge) (v : Fin P.numCrossings → Fin 2) : Type :=
  {x : P.mirror.Circle (mirrorState v) → Bool // x (P.mirror.circleOf (mirrorState v) p) = false}

/-- **The first page in the reduced theory** is the reduced Khovanov complex of the mirror image if
its groups are free on the labellings in which the marked circle has the label `1` and the maps of
the edges multiply and comultiply the labels. -/
theorem exists_cubeDifferential_eq_reduced (p : P.mirror.Edge)
    (φ : ∀ v, (ReducedLabelling p v → ℤ) ≃+ M v)
    (hf : ∀ u i (h : u i = 0) g, f u i h (φ _ g) = φ u fun y => ∑ x, g x *
      edgeIncidence mulCoeff comulCoeff P.mirror i (enhance ⟨_, x.1⟩) (enhance ⟨u, y.1⟩)) :
    ∃ e : DirectSum _ M ≃+ (ReducedState P.mirror p → ℤ),
      ∀ x, e (cubeDifferential M f x) = reducedDifferential ℤ P.mirror p (e x) := by
  let E : (Σ v, ReducedLabelling p v) ≃ ReducedState P.mirror p :=
    Equiv.ofBijective (fun z => ⟨enhance ⟨z.1, z.2.1⟩, z.2.2⟩) ⟨fun z w h => by
      obtain ⟨v, x, hx⟩ := z
      obtain ⟨w, y, hy⟩ := w
      obtain rfl : v = w := congrArg Sigma.fst (enhance_bijective.1 (congrArg Subtype.val h))
      obtain rfl : x = y := by simpa using enhance_bijective.1 (congrArg Subtype.val h)
      rfl, fun ⟨s, hs⟩ => by
      obtain ⟨⟨v, x⟩, rfl⟩ := enhance_bijective.2 s
      exact ⟨⟨v, x, hs⟩, rfl⟩⟩
  obtain ⟨e, he⟩ := exists_cubeDifferential_eq_sum E (fun v u i x y =>
    edgeIncidence mulCoeff comulCoeff P.mirror i (enhance ⟨v, x.1⟩) (enhance ⟨u, y.1⟩))
    (fun v u i x y h => edgeIncidence_enhance_eq_zero h x.1 y.1) f φ hf
  refine ⟨e, fun x => funext fun s => ?_⟩
  obtain ⟨⟨u, y⟩, rfl⟩ := E.surjective s
  rw [he]
  refine Eq.trans ?_ (E.sum_comp fun z => e x z * (reducedIncidence P.mirror p z (E ⟨u, y⟩) : ℤ))
  exact Finset.sum_congr rfl fun z _ => congrArg _
    ((incidence_enhance z.1 u z.2.1 y.1).symm.trans (Int.cast_id).symm)

end FurtherProofs.SingularCube
