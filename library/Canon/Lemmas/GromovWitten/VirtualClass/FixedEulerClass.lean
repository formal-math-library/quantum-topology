/-
The Euler class of a torus bundle and the equivariant Chern classes over fixed points.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FixedChernClass
import Canon.Lemmas.GromovWitten.VirtualClass.TorusBundleSummands

/-!
# The last equivariant Chern class over a product of moduli spaces

Let the multiplicative group act on a complex vector bundle `p : W → M`.  Let a product of moduli
spaces of stable curves map to the fixed points of `M`, and let a torus bundle `B` over it map to
`W`, isomorphically on the fibres, so that the group acts on the summands of `B` with their weights.
Then the last equivariant Chern class of `p` has the value `B.eulerClass` on the product.  Weights
may be fractions `k i / m`: then `t ^ m` acts on the summand `i` as the number `t ^ k i`.  The
parameter of the group may have any value other than zero.  If the weights of `B` are all moved by
the number `s`, then `B.eulerClass` is the polynomial in `s` whose coefficients are the values of
the equivariant Chern classes.

## Main definitions

* `GromovWitten.FixedMaps.TorusBundle.IsTorusMap`: the maps of a torus bundle to `W`.

## Main results

* `GromovWitten.FixedMaps.TorusBundle.exists_homeomorph_orbibundle`: a torus bundle is a vector
  bundle over an orbifold.
* `GromovWitten.FixedMaps.TorusBundle.IsTorusMap.sum_eval_fixedPullback`: the values of the Chern
  classes.
-/

open AlgebraicTopology Finset StableMappingClass StableMappingClass.Moduli
  StableMappingClass.Recon Topology

noncomputable section

namespace GromovWitten

universe u v

/-- The pull-back of even classes between universes. -/
def evenTransport {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : evenRing Y →ₐ[ℂ] evenRing X :=
  ((cohomologyRingTransport ℂ f).comp (evenRing Y).val).codRestrict _ fun x k hk => by
    have h : x.1 k = 0 := by
      have h1 := congrArg (· k) (x.2 k hk)
      exact ((DirectSum.component.lof_self ℂ k (x.1 k)).symm.trans h1 :)
    change ComplexCohomology.of k (cohomologyRingTransport ℂ f x.1 k) = 0
    rw [cohomologyRingTransport_apply, h, map_zero, map_zero]

namespace FixedMaps

open StableNodalCurve (Moduli)

variable {V : Type} [Fintype V] {g n : V → ℕ}

variable (g n) in
/-- A product of moduli spaces of stable curves, in the lowest universe. -/
abbrev SmallProduct : Type :=
  ∀ j, SmallModuli (g ((Fintype.equivFin V).symm j)) (n ((Fintype.equivFin V).symm j))

variable (g n) in
/-- The product of the moduli spaces and its copy. -/
def toSmallProduct : (∀ v, Moduli (g v) (n v)) ≃ₜ SmallProduct g n :=
  (Homeomorph.piCongrLeft (Fintype.equivFin V).symm).symm.trans
    (.piCongrRight fun _ => toSmallModuli _ _)

variable (g n) in
/-- The map of the copy to the product of the moduli spaces. -/
def ofSmallProduct : C(SmallProduct g n, ∀ v, Moduli (g v) (n v)) :=
  (toSmallProduct g n).symm

/-- The total space of a torus bundle is that of an orbibundle. -/
theorem TorusBundle.exists_homeomorph_orbibundle (B : TorusBundle g n)
    (hg : ∀ v, 2 < 2 * g v + n v) :
    ∃ (D : ℕ) (chart : SmallProduct g n → OrbifoldChart D (SmallProduct g n)) (w : Fin B.rank → ℕ)
      (E : Orbibundle chart w) (i : B.Total ≃ₜ E.Total), (∀ j, w j = 1) ∧
      (∀ (a : ℂ) x, i (a • x) = a • i x) ∧ ∀ x, E.proj (i x) = toSmallProduct g n (B.proj x) := by
  classical
  let ι (v) := Σ i : {i // B.vertex i = v}, B.coord i
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let e' (v) : Fin (Fintype.card (ι v)) ≃ ι v := (Fintype.equivFin (ι v)).symm
  choose k hk hks _ using fun v => (B.part v).exists_homeomorph_small (e' v) (fun _ => one_pos)
    (hg v)
  obtain ⟨r, hr⟩ : ∃ r, r = B.rank := ⟨_, rfl⟩
  have hr' : ∑ j, Fintype.card (ι (e j)) = r := by
    rw [e.sum_comp fun v => Fintype.card (ι v), hr]
    simp only [ι, Fintype.card_sigma]
    exact Fintype.sum_fiberwise B.vertex fun i => Fintype.card (B.coord i)
  rw [← hr]
  subst hr'
  refine ⟨_, _, _, .pi fun j => ((B.part (e j)).reindex (e' (e j))).smallOrbibundle
    (fun _ => one_pos) (hg (e j)), B.partsHomeomorph.trans ((Homeomorph.piCongrLeft e).symm.trans
      (.piCongrRight fun j => k (e j))), fun _ => rfl, fun a x => funext fun j =>
        (congrArg (k (e j)) (B.parts_smul a x (e j))).trans (hks (e j) a _).symm, fun x => ?_⟩
  exact Quotient.inductionOn x fun x => funext fun j => hk (e j) _

attribute [local instance] nonzeroSeqAction VirtualClass.scalarAction

namespace TorusBundle

variable {B : TorusBundle g n} {W M : Type} [TopologicalSpace W] [TopologicalSpace M]
  [MulAction (Unit → ℂˣ) W] [MulAction (Unit → ℂˣ) M] [MulAction ℂ W]

/-- The vectors of a torus bundle, as vectors of `W` over fixed points of `M`.  The group acts on
them with the weights `k i / m`: the number `t ^ m` acts on the summand `i` as `t ^ k i`. -/
structure IsTorusMap (m : ℤ) (k : B.index → ℤ) (p : C(W, M))
    (f : C(∀ v, Moduli (g v) (n v), M)) (q : C(B.Total, W)) : Prop where
  map_smul : ∀ (a : ℂ) x, q (a • x) = a • q x
  eq_zero : ∀ x, (0 : ℂ) • q x = q x → (0 : ℂ) • x = x
  torus : ∀ (t : ℂˣ) {C} (x : B.fibre C), (fun _ => t ^ m : Unit → ℂˣ) • q (.mk x) =
    q (.mk fun i => ((t ^ k i : ℂˣ) : ℂ) • x i)
  proj : ∀ x, p (q x) = f (B.proj x)

omit [MulAction (Unit → ℂˣ) M] in
/-- The vectors of one weight. -/
theorem IsTorusMap.isWeightMap {m : ℤ} {k : B.index → ℤ} {p : C(W, M)}
    {f : C(∀ v, Moduli (g v) (n v), M)} {q : C(B.Total, W)} (h : IsTorusMap m k p f q)
    (P : B.index → Prop) {l : ℤ} (hl : ∀ i, P i → k i = l) {D r : ℕ}
    {chart : SmallProduct g n → OrbifoldChart D (SmallProduct g n)} {w : Fin r → ℕ}
    {E : Orbibundle chart w} {i : (B.restrict P).Total ≃ₜ E.Total}
    (hi : ∀ (a : ℂ) x, i (a • x) = a • i x)
    (hp : ∀ x, E.proj (i x) = toSmallProduct g n ((B.restrict P).proj x)) :
    VirtualClass.IsWeightMap m l p (f.comp (ofSmallProduct g n)) E
      (q.comp ((B.inclusion P).comp (i.symm : C(_, _)))) where
  map_smul a := i.surjective.forall.2 fun x => by
    rw [← hi]
    change q (B.inclusion P (i.symm (i (a • x)))) = a • q (B.inclusion P (i.symm (i x)))
    rw [i.symm_apply_apply, i.symm_apply_apply, inclusion_smul, h.map_smul]
  eq_zero := i.surjective.forall.2 fun x hx => by
    change (0 : ℂ) • q (B.inclusion P (i.symm (i x))) = q (B.inclusion P (i.symm (i x))) at hx
    rw [i.symm_apply_apply] at hx
    rw [← hi]
    refine congrArg i (B.injective_inclusion P ?_)
    rw [inclusion_smul, h.eq_zero _ hx]
  torus t := i.surjective.forall.2 fun x => by
    change (fun _ => t ^ m : Unit → ℂˣ) • q (B.inclusion P (i.symm (i x))) =
      ((t ^ l : ℂˣ) : ℂ) • q (B.inclusion P (i.symm (i x)))
    rw [i.symm_apply_apply, ← h.map_smul]
    refine Quotient.inductionOn x fun x => (h.torus t (B.extend x.1 P x.2)).trans
      (congrArg (fun y => q (.mk y)) (funext fun i => ?_))
    change ((t ^ k i : ℂˣ) : ℂ) • B.extend x.1 P x.2 i = ((t ^ l : ℂˣ) : ℂ) • B.extend x.1 P x.2 i
    by_cases hi : P i
    · rw [hl i hi]
    · rw [extend_of_neg hi, smul_zero, smul_zero]
  proj := i.surjective.forall.2 fun x => by
    change p (q (B.inclusion P (i.symm (i x)))) = f ((toSmallProduct g n).symm (E.proj (i x)))
    rw [i.symm_apply_apply, hp, Homeomorph.symm_apply_apply, h.proj]
    exact Quotient.inductionOn x fun _ => rfl

variable [T2Space M] [ContinuousSMul (Unit → ℂˣ) M] [SMulCommClass (Unit → ℂˣ) ℂ W]

/-- The equivariant Chern classes over the fixed points, on the copy of the product. -/
private theorem IsTorusMap.sum_eval_ofSmallProduct {p : C(W, M)}
    {hp : ∀ (t : Unit → ℂˣ) x, p (t • x) = t • p x}
    {c : ℕ → ComplexCohomology (HomotopyQuotient Unit M)}
    (hc : IsChernClasses (VirtualClass.quotientProj p hp) B.rank c) {m : ℤ} (hm : m ≠ 0)
    {s u : ℂ} (hu : u ≠ 0) {k : B.index → ℤ} (hk : ∀ i, B.weight i = s + k i / m * u)
    {f : C(∀ v, Moduli (g v) (n v), M)} (hf : ∀ (t : Unit → ℂˣ) y, t • f y = f y)
    {q : C(B.Total, W)} (h : IsTorusMap m k p f q) (hg : ∀ v, 2 < 2 * g v + n v) :
    ∑ j ∈ range (B.rank + 1), s ^ (B.rank - j) • (fixedPullback (f.comp (ofSmallProduct g n))
      (fun t _ => hf t _) (c j)).eval (algebraMap ℂ _ u) =
        (evenTransport (ofSmallProduct g n) (B.eulerClass hg) : evenRing (SmallProduct g n)) := by
  classical
  have hinj : ∀ {a b : ℤ}, (s + a / m * u : ℂ) = s + b / m * u ↔ a = b := fun {a b} => by
    rw [add_right_inj, mul_left_inj' hu, div_left_inj' (Int.cast_ne_zero.2 hm), Int.cast_inj]
  obtain ⟨c', hc', he⟩ := B.exists_isChernClasses hg
  choose D chart w E i hw hi hp' using fun l : univ.image k =>
    (B.restrict fun i => B.weight i = s + (l : ℤ) / m * u).exists_homeomorph_orbibundle hg
  have hne (v) : Nonempty (SmallModuli (g v) (n v)) :=
    have := nonempty_moduli (hg v)
    (toSmallModuli (g v) (n v)).symm.nonempty
  have h1 := VirtualClass.sum_eval_fixedPullback_eq_prod (f := f.comp (ofSmallProduct g n))
    (fun t _ => hf t _) hc hu (k := fun l : univ.image k => l.1) hm Subtype.val_injective hw
    (fun l => h.isWeightMap _ (fun j hj => hinj.1 ((hk j).symm.trans hj)) (hi l) (hp' l)) ?_
    (cl := fun l j => evenTransport (ofSmallProduct g n) (c' (s + l.1 / m * u) j))
    (fun l => ?_) s
  · refine h1.trans (congrArg Subtype.val ?_)
    have h2 : univ.image B.weight = (univ.image k).image fun l : ℤ => (s + l / m * u : ℂ) := by
      rw [image_image]
      exact image_congr fun i _ => hk i
    rw [he, map_prod, h2, prod_image fun a _ b _ hab => hinj.1 hab]
    refine Eq.trans (prod_congr rfl fun l _ => ?_) (prod_coe_sort _ _)
    rw [map_sum]
    exact sum_congr rfl fun j _ =>
      ((evenTransport (ofSmallProduct g n)).toLinearMap.map_smul _ _).symm
  · have h2 : ∀ l : ℤ, (B.restrict fun i => B.weight i = s + l / m * u).rank =
        ∑ i with k i = l, Fintype.card (B.coord i) := fun l =>
      (sum_subtype _ (fun i => (mem_filter_univ i).trans (by
        beta_reduce
        rw [hk, hinj])) fun i => Fintype.card (B.coord i)).symm
    simp only [h2]
    exact (sum_coe_sort _ _).trans
      (sum_fiberwise_of_maps_to (fun i _ => mem_image_of_mem k (mem_univ i)) _)
  · exact isChernClasses_transport_of (toSmallProduct g n).symm (i l).symm
      (fun a x => (i l).symm_apply_eq.2 (by rw [hi, (i l).apply_symm_apply]))
      (fun x => ((toSmallProduct g n).symm_apply_eq.2 (by rw [← hp', (i l).apply_symm_apply])).symm)
      (hc' _)

/-- **The equivariant Chern classes over fixed points**: their values at a number `u` are the
coefficients of the equivariant Euler class of a torus bundle with the weights `s + k i / m * u`, as
a polynomial in `s`. -/
theorem IsTorusMap.sum_eval_fixedPullback {p : C(W, M)}
    {hp : ∀ (t : Unit → ℂˣ) x, p (t • x) = t • p x}
    {c : ℕ → ComplexCohomology (HomotopyQuotient Unit M)}
    (hc : IsChernClasses (VirtualClass.quotientProj p hp) B.rank c) {m : ℤ} (hm : m ≠ 0)
    {s u : ℂ} (hu : u ≠ 0) {k : B.index → ℤ} (hk : ∀ i, B.weight i = s + k i / m * u)
    {f : C(∀ v, Moduli (g v) (n v), M)} (hf : ∀ (t : Unit → ℂˣ) y, t • f y = f y)
    {q : C(B.Total, W)} (h : IsTorusMap m k p f q) (hg : ∀ v, 2 < 2 * g v + n v) {F : Type}
    [TopologicalSpace F] (σ : C(F, ∀ v, Moduli (g v) (n v))) :
    ∑ j ∈ range (B.rank + 1), s ^ (B.rank - j) •
      (fixedPullback (f.comp σ) (fun t _ => hf t _) (c j)).eval (algebraMap ℂ _ u) =
        cohomologyRingTransport ℂ σ (B.eulerClass hg) := by
  let τ : C(F, SmallProduct g n) := (toSmallProduct g n : C(_, SmallProduct g n)).comp σ
  have hτ : (ofSmallProduct g n).comp τ = σ :=
    ContinuousMap.ext fun x => (toSmallProduct g n).symm_apply_apply (σ x)
  have h1 : ∀ (σ : C(F, ∀ v, Moduli (g v) (n v))) x, (ofSmallProduct g n).comp τ = σ →
      (fixedPullback (f.comp σ) (fun t _ => hf t _) x).eval (algebraMap ℂ _ u) =
        ComplexCohomology.pullback τ ((fixedPullback (f.comp (ofSmallProduct g n))
          (fun t _ => hf t _) x).eval (algebraMap ℂ _ u)) := by
    rintro _ x rfl
    refine (congrArg _ (fixedPullback_comp (f.comp (ofSmallProduct g n)) (fun t _ => hf t _) τ
      x)).trans ((Polynomial.eval₂_map _ _ _).trans ?_)
    refine Eq.trans ?_ (Polynomial.hom_eval₂ _ (RingHom.id _)
      (ComplexCohomology.pullback τ).toRingHom _).symm
    exact congrArg (fun a => Polynomial.eval₂ _ a _) (AlgHom.commutes _ u).symm
  refine (sum_congr rfl fun j _ => (congrArg _ (h1 σ (c j) hτ)).trans
    (_root_.map_smul (ComplexCohomology.pullback τ) (s ^ (B.rank - j)) _).symm).trans ?_
  rw [← map_sum, sum_eval_ofSmallProduct hc hm hu hk hf h hg, ← hτ,
    ← cohomologyRingTransport_cohomologyRingTransport, cohomologyRingTransport_eq_map]
  rfl

end TorusBundle

end FixedMaps

end GromovWitten
