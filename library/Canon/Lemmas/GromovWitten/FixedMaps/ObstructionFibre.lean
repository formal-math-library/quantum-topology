/-
The obstructions of an assembled map as a fibre of a bundle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyFormAction
import Canon.Lemmas.GromovWitten.FixedMaps.FormNaturality
import Canon.Lemmas.GromovWitten.FixedMaps.ObstructionBundle
import Canon.Lemmas.GromovWitten.FixedMaps.TorusRepresentations

/-!
# The obstructions of an assembled map in the directions of a line bundle

Let `f` be a stable map from a curve `C` to the sphere that is put together along a numbered graph.
The space `H¹(C, f^*O(l))` is the dual of that of the regular differentials with values in
`f^*O(-l)`.  If `l` is negative or `f` is constant, it is the fibre of `obstructionBundle`.

## Main definition

* `GromovWitten.FixedMaps.IsAssembly.obstructionEquiv`.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.obstructionEquiv_torusAction`: the action of the torus.
* `GromovWitten.FixedMaps.IsAssembly.obstructionEquiv_map`: isomorphisms of maps.
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- The ends of covers at a point where two covers meet. -/
theorem IsCrossing.coverEnds_eq {s t : Fin e × Bool} (h : IsCrossing Γ m s t) :
    coverEnds Γ m (slotVertex Γ m (.inl s)) = {s, t} := by
  ext r
  rw [coverEnds, Finset.mem_filter_univ, ← mem_slots, h.2]
  simp

variable (Γ m) in
/-- The points where two covers meet, by the two ends or by the vertex. -/
def crossingEquiv : Crossing Γ m ≃ DoublePoint Γ m :=
  .ofBijective (fun p => ⟨slotVertex Γ m (.inl p.1.1), p.2.1, by
    rw [p.2.coverEnds_eq, Finset.card_pair p.2.ne]⟩) ⟨fun p q h => by
      have h1 := p.2.2.symm.trans ((congrArg (slots Γ m) (congrArg Subtype.val h)).trans q.2.2)
      simp only [List.cons.injEq, Sum.inl.injEq, and_true] at h1
      exact Subtype.ext (Prod.ext h1.1 h1.2), fun ⟨v, hv, hc⟩ => by
        obtain ⟨s, t, hst, h⟩ := Finset.card_eq_two.1 hc
        have hs : slotVertex Γ m (.inl s) = v := by
          have h1 : s ∈ coverEnds Γ m v := by simp [h]
          simpa [coverEnds] using h1
        have ht : slotVertex Γ m (.inl t) = v := by
          have h1 : t ∈ coverEnds Γ m v := by simp [h]
          simpa [coverEnds] using h1
        obtain h1 | h1 := isCrossing_or hst (hs.trans ht.symm) (hs ▸ hv)
        exacts [⟨⟨(s, t), h1⟩, Subtype.ext hs⟩, ⟨⟨(t, s), h1⟩, Subtype.ext ht⟩]⟩

variable {C C' : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)}
  {f f' : StableMap g (h + n) d} {i : ∀ v, (C v).carrier → f.curve.carrier}
  {i' : ∀ v, (C' v).carrier → f'.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}
  {j' : Fin e → OnePoint ℂ → f'.curve.carrier} {l : ℤ} {t : ℂ}
  {ξ : atlas ℂ f.curve.carrier → ℂ → ℂ}

variable (Γ m C) in
/-- The vectors of a fibre of `obstructionBundle` by their components. -/
def obstructionFibreEquiv (t w : ℂ) (l : ℤ) : (obstructionBundle Γ m t w l).fibre C ≃ₗ[ℂ]
    (∀ v : CurveVertex Γ m, Module.Dual ℂ
      (poleForms (C v).node ((C v).mark '' endMarks Γ m v (numPoints Γ m v)))) ×
        (Crossing Γ m → ℂ) × ∀ k, Finset.Ioo (0 : ℤ) (-l * (Γ.degree k : ℕ)) → ℂ where
  toFun x := (fun v => x ⟨false, v, ()⟩, fun p => x ⟨true, false, crossingEquiv Γ m p, ()⟩ (),
    fun k r => x ⟨true, true, k, r, ()⟩ ())
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p
    | ⟨false, v, _⟩ => p.1 v
    | ⟨true, false, v, _⟩ => fun _ => p.2.1 ((crossingEquiv Γ m).symm v)
    | ⟨true, true, k, r, _⟩ => fun _ => p.2.2 k r
  left_inv x := by
    funext ⟨s, y⟩
    cases s
    · rfl
    · obtain ⟨s, y⟩ := y
      cases s
      · funext u
        change x ⟨true, false, crossingEquiv Γ m ((crossingEquiv Γ m).symm y.1), ()⟩ () = _
        rw [Equiv.apply_symm_apply]
        rfl
      · rfl
  right_inv p := Prod.ext rfl (Prod.ext (funext fun c => by
    change p.2.1 ((crossingEquiv Γ m).symm (crossingEquiv Γ m c)) = _
    rw [Equiv.symm_apply_apply]) rfl)

/-- The torus multiplies the components by weights. -/
theorem obstructionFibreEquiv_torusAction (t w : ℂ) (l : ℤ)
    (x : (obstructionBundle Γ m t w l).fibre C) :
    obstructionFibreEquiv Γ m C t w l ((obstructionBundle Γ m t w l).torusAction C x) =
      (fun v => frameWeight t w l v.1.isRight • (obstructionFibreEquiv Γ m C t w l x).1 v,
        fun c => frameWeight t w l c.1.1.2 * (obstructionFibreEquiv Γ m C t w l x).2.1 c,
        fun k (r : Finset.Ioo (0 : ℤ) (-l * Γ.degree k)) =>
          (w + (r : ℤ) * (t / (Γ.degree k : ℕ))) *
            (obstructionFibreEquiv Γ m C t w l x).2.2 k r) := by
  refine Prod.ext rfl (Prod.ext (funext fun c => ?_) rfl)
  dsimp only
  rw [← isRight_slotVertex (Γ := Γ) (m := m) c.1.1]
  rfl

/-- Isomorphisms of the curves at the vertices act on the first components only. -/
theorem obstructionFibreEquiv_map (t w : ℂ) (l : ℤ)
    {φ : ∀ v, Biholomorph (C v).carrier (C' v).carrier} (hφ : ∀ v, IsNodalIso (C v) (C' v) (φ v))
    (x : (obstructionBundle Γ m t w l).fibre C) :
    obstructionFibreEquiv Γ m C' t w l ((obstructionBundle Γ m t w l).map φ hφ x) =
      (fun v => (obstructionFibreEquiv Γ m C t w l x).1 v ∘ₗ
        ((poleBundle _ (endMarks Γ m v.1 (numPoints Γ m v.1))).map (φ v) (hφ v)).symm.toLinearMap,
          (obstructionFibreEquiv Γ m C t w l x).2) :=
  rfl

instance : Fintype (Crossing Γ m) :=
  .ofEquiv _ (crossingEquiv Γ m).symm

section Dual

variable {V X K : Type*} [Fintype V] [DecidableEq V] [Fintype X] [Fintype K] [DecidableEq K]
  {P : V → Type*} [∀ v, AddCommGroup (P v)] [∀ v, Module ℂ (P v)] {I : K → Type*}
  [∀ k, Fintype (I k)]

variable (X P I) in
/-- The linear forms on a product are families of linear forms. -/
def dualProdEquiv : ((∀ v, Module.Dual ℂ (P v)) × (X → ℂ) × ∀ k, I k → ℂ) ≃ₗ[ℂ]
    Module.Dual ℂ ((∀ v, P v) × (X → ℂ) × ∀ k, I k → ℂ) :=
  ((LinearMap.lsum ℂ P ℂ).prodCongr (((Module.piEquiv X ℂ ℂ).prodCongr
    ((LinearEquiv.piCongrRight fun k => Module.piEquiv (I k) ℂ ℂ) ≪≫ₗ
      LinearMap.lsum ℂ (fun k => I k → ℂ) ℂ)) ≪≫ₗ LinearMap.coprodEquiv ℂ)) ≪≫ₗ
        LinearMap.coprodEquiv ℂ

theorem dualProdEquiv_apply (x : (∀ v, Module.Dual ℂ (P v)) × (X → ℂ) × ∀ k, I k → ℂ)
    (p : (∀ v, P v) × (X → ℂ) × ∀ k, I k → ℂ) : dualProdEquiv X P I x p =
      ∑ v, x.1 v (p.1 v) + (∑ c, p.2.1 c * x.2.1 c + ∑ k, ∑ r, p.2.2 k r * x.2.2 k r) := by
  simp [dualProdEquiv, Module.piEquiv_apply_apply]

end Dual

namespace IsAssembly

/-- **The space `H¹(C, f^*O(l))`**, the dual of that of the regular differentials with values in
`f^*O(-l)`, as the fibre of `obstructionBundle`, if `l` is negative or `f` is constant. -/
def obstructionEquiv (hA : IsAssembly Γ m C f i j) (hl : e = 0 ∨ 0 < -l) (t w : ℂ) :
    (obstructionBundle Γ m t w l).fibre C ≃ₗ[ℂ]
      Module.Dual ℂ (lineForms f.curve.node f.toFun (-l)) :=
  obstructionFibreEquiv Γ m C t w l ≪≫ₗ dualProdEquiv _ _ _ ≪≫ₗ
    (LinearEquiv.ofBijective _ (hA.bijective_formCoordinates hl)).dualMap

theorem obstructionEquiv_apply (hA : IsAssembly Γ m C f i j) (hl : e = 0 ∨ 0 < -l) (t w : ℂ)
    (x : (obstructionBundle Γ m t w l).fibre C) (θ : lineForms f.curve.node f.toFun (-l)) :
    hA.obstructionEquiv hl t w x θ =
      ∑ v : CurveVertex Γ m, (obstructionFibreEquiv Γ m C t w l x).1 v
        ((hA.formCoordinates (-l) θ).1 v) + (∑ c, (hA.formCoordinates (-l) θ).2.1 c *
          (obstructionFibreEquiv Γ m C t w l x).2.1 c + ∑ k, ∑ r,
            (hA.formCoordinates (-l) θ).2.2 k r * (obstructionFibreEquiv Γ m C t w l x).2.2 k r) :=
  dualProdEquiv_apply _ _

/-- The torus acts on `H¹(C, f^*O(l))` as on the fibre. -/
theorem obstructionEquiv_torusAction (hA : IsAssembly Γ m C f i j) (hl : e = 0 ∨ 0 < -l)
    (hξ : IsTorusField f.curve.node f.toFun t ξ)
    (h0 : ∀ (e : atlas ℂ f.curve.carrier) z, (∀ k, e.1.symm z ∉ range (j k)) → ξ e z = 0) (w : ℂ)
    (x : (obstructionBundle Γ m t w l).fibre C) :
    hA.obstructionEquiv hl t w ((obstructionBundle Γ m t w l).torusAction C x) =
      obstructionAction f.mdifferentiable f.toFun_node hξ w l (hA.obstructionEquiv hl t w x) := by
  refine LinearMap.ext fun θ => ?_
  obtain ⟨h1, h2, h3⟩ := hA.formCoordinates_formAction hξ h0 (-w) θ
  have hw (b : Bool) : frameWeight t (-w) (-l) b = -frameWeight t w l b := by
    rw [frameWeight, frameWeight]
    split_ifs <;> push_cast <;> ring
  refine Eq.trans ?_ (congrArg Neg.neg (hA.obstructionEquiv_apply hl t w x _)).symm
  rw [obstructionEquiv_apply, obstructionFibreEquiv_torusAction]
  generalize obstructionFibreEquiv Γ m C t w l x = y
  generalize hA.formCoordinates (-l) θ = p at h1 h2 h3 ⊢
  generalize hA.formCoordinates (-l) _ = p' at h1 h2 h3 ⊢
  rw [neg_add, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => ?_) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun c _ => ?_) (Finset.sum_congr rfl fun k _ => ?_))
  · rw [h1, map_smul, hw, neg_smul, neg_neg]
    rfl
  · rw [h2, hw]
    ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [h3]
    ring

/-- **Isomorphisms of assembled maps** act on `H¹(C, f^*O(l))` as on the fibres. -/
theorem obstructionEquiv_map (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ m C' f' i' j')
    (hl : e = 0 ∨ 0 < -l) (t w : ℂ) {H : Biholomorph f.curve.carrier f'.curve.carrier}
    (hH : f.IsIso f' H) {φ : ∀ v, Biholomorph (C v).carrier (C' v).carrier}
    (hφ : ∀ v, IsNodalIso (C v) (C' v) (φ v))
    (hi : ∀ v, ¬ IsPoint Γ m v → ∀ x, H.toEquiv (i v x) = i' v ((φ v).toEquiv x))
    (hj : ∀ k z, H.toEquiv (j k z) = j' k z) (x : (obstructionBundle Γ m t w l).fibre C) :
    hA'.obstructionEquiv hl t w ((obstructionBundle Γ m t w l).map φ hφ x) =
      (hH.pullForms (-l)).dualMap (hA.obstructionEquiv hl t w x) := by
  refine LinearMap.ext fun θ => ?_
  obtain ⟨h1, h2, h3⟩ := hA.formCoordinates_pullForms hA' hH hi (ζ := fun _ => 1)
    (fun k z => (hj k z).trans (by induction z using OnePoint.rec <;> simp)) θ
  refine Eq.trans ?_ (hA.obstructionEquiv_apply hl t w x _).symm
  rw [obstructionEquiv_apply, obstructionFibreEquiv_map]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => congrArg
    ((obstructionFibreEquiv Γ m C t w l x).1 v) ?_) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun c _ => ?_) (Finset.sum_congr rfl fun k _ => ?_))
  · refine (poleMap _ (φ v) (hφ v)).symm_apply_eq.2 (Subtype.ext ?_)
    have h4 := ((hA'.formCoordinates (-l) θ).1 v).2.1
    rw [coe_poleMap, h1, ← pullForm_comp (h := (φ v).toEquiv.symm) (i := (φ v).toEquiv)
      (φ v).mdifferentiable_invFun (φ v).mdifferentiable_toFun h4, Equiv.self_comp_symm,
      pullForm_id h4]
  · exact congrArg (· * _) (h2 c).symm
  · exact Finset.sum_congr rfl fun r _ => congrArg (· * _) (by rw [h3, one_zpow, one_mul])

end IsAssembly

end GromovWitten.FixedMaps
