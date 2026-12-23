/-
Differentials with given residues at the marked points for discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DiscResidues
import Canon.Lemmas.GromovWitten.FixedMaps.MarkExistence
import Canon.Lemmas.GromovWitten.FixedMaps.MarkTorus
import Canon.Lemmas.GromovWitten.FixedMaps.SectionBundle

/-!
# Differentials with given residues at the marked points for discs

The residues of a differential with values in the pull back of `O(-l)` at the marked points for the
discs are arbitrary at some of these points, and those at the others follow by the residue theorem.
We choose, for all fixed maps with a numbered graph, differentials with the residue `1` at one of
these points and `0` at the others, so that isomorphisms of maps respect them and that they converge
when the maps do.

## Main definitions

* `GromovWitten.FixedMaps.IsFreeDisc`: the points with arbitrary residues.

## Main results

* `GromovWitten.FixedMaps.exists_discForm`: the choice of the differentials.
-/

open Filter Function Set Topology RiemannSurface GromovWitten.TorusKnotBrane
  StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- **Differentials on the curve of a vertex** with the residue `1` at the place of `x`, with `-1`
at that of `x'` and `0` at the others, chosen naturally and continuously for all stable curves. -/
theorem exists_slotForms {x x' : Fin e × Bool ⊕ Fin (h + n)} (hx : x ≠ x')
    (hxx' : slotVertex Γ m x' = slotVertex Γ m x) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    (hp : ∀ y : Fin (numPoints Γ m v), (slots Γ m v)[(y : ℕ)]? = some x ∨
      (slots Γ m v)[(y : ℕ)]? = some x' → y ∈ poleMarks Γ m v) :
    ∃ τ : ∀ C : StableNodalCurve (Γ.genus v) (numPoints Γ m v),
        poleForms C.node (C.mark '' poleMarks Γ m v),
      (v ≠ slotVertex Γ m x → ∀ C, τ C = 0) ∧
      (∀ C (y : Fin (numPoints Γ m v)) z, (slots Γ m v)[(y : ℕ)]? = some z →
        HasSimpleResidue (τ C).1 (C.mark y) (if z = x then 1 else if z = x' then -1 else 0)) ∧
      (∀ {C D : StableNodalCurve (Γ.genus v) (numPoints Γ m v)}
        (f : Biholomorph C.carrier D.carrier) (hf : IsNodalIso C D f),
          poleMap (poleMarks Γ m v) f hf (τ C) = τ D) ∧
      ∀ {C : StableNodalCurve (Γ.genus v) (numPoints Γ m v)}
        {D : ℕ → StableNodalCurve (Γ.genus v) (numPoints Γ m v)}
        {φ : ∀ k, C.carrier → (D k).carrier}, IsNearLimit C D φ →
          TendsToForm atTop φ (range (specialPoint C)) (fun k => (τ (D k)).1) (τ C).1 := by
  have hN : numPoints Γ m v = (slots Γ m v).length := by rw [numPoints, if_neg hv]
  by_cases hvx : v = slotVertex Γ m x
  · obtain ⟨y₁, h1, h1'⟩ := exists_getElem?_slots (Γ := Γ) (m := m) x
    obtain ⟨y₂, h2, h2'⟩ := exists_getElem?_slots (Γ := Γ) (m := m) x'
    rw [← hvx] at h1 h1'
    rw [hxx', ← hvx] at h2 h2'
    rw [← hN] at h1 h2
    set i₁ : Fin (numPoints Γ m v) := ⟨y₁, h1⟩
    set i₂ : Fin (numPoints Γ m v) := ⟨y₂, h2⟩
    have hi : i₁ ≠ i₂ := fun h => hx (Option.some_injective _ (h1'.symm.trans
      ((congrArg (fun i : Fin _ => (slots Γ m v)[(i : ℕ)]?) h).trans h2')))
    have hi₁ := hp i₁ (.inl h1')
    have hi₂ := hp i₂ (.inr h2')
    obtain ⟨τ, h3, h4, h5⟩ := exists_poleSection (g := Γ.genus v) (S := poleMarks Γ m v)
      (i := i₁) (j := i₂) hi₁ hi₂ hi
    refine ⟨τ, fun h => absurd hvx h, fun C y z hz => ?_, h4, h5⟩
    obtain ⟨r, hr⟩ := (τ C).2.2.2 (C.mark i₂) ⟨i₂, hi₂, rfl⟩
    have h6 := sum_residue_marks (r := fun y => if y = i₁ then 1 else if y = i₂ then r else 0)
      (τ C).2 fun y _ => by
        split_ifs with h h'
        · exact h ▸ (h3 C).1
        · exact h' ▸ hr
        · exact (h3 C).2 y h h'
    rw [Finset.sum_eq_add i₁ i₂ hi (fun y _ h => by rw [if_neg h.1, if_neg h.2])
      (fun h => absurd hi₁ h) (fun h => absurd hi₂ h), if_pos rfl, if_neg hi.symm, if_pos rfl] at h6
    obtain rfl := eq_neg_of_add_eq_zero_right h6
    split_ifs with h h'
    · obtain rfl : y = i₁ := Fin.ext ((place_eq Γ m (h ▸ hz)).symm.trans (place_eq Γ m h1'))
      exact (h3 C).1
    · obtain rfl : y = i₂ := Fin.ext ((place_eq Γ m (h' ▸ hz)).symm.trans (place_eq Γ m h2'))
      exact hr
    · refine (h3 C).2 y (fun hy => h ?_) fun hy => h' ?_
      exacts [Option.some_injective _ (hz.symm.trans (hy ▸ h1')),
        Option.some_injective _ (hz.symm.trans (hy ▸ h2'))]
  · refine ⟨0, fun _ _ => rfl, fun C y z hz => ?_, fun f hf => map_zero _, fun {C D φ} H => ?_⟩
    · have hz' := slotVertex_of_getElem? hz
      rw [if_neg fun h => hvx (hz'.symm.trans (congrArg _ h)),
        if_neg fun h => hvx (hz'.symm.trans ((congrArg _ h).trans hxx'))]
      simp [HasSimpleResidue]
    · intro y hy z r ψ hyz hz w hw
      simp

variable (Γ) in
/-- The residue at the marked point of the disc `j` is **free**: if `l` is negative and there are
covers, this holds for all discs, as the residue can be balanced at the end of a cover.  Else the
residues at every vertex add up to zero, and this holds for all discs but the first at each
vertex. -/
def IsFreeDisc (l : ℤ) (j : Fin h) : Prop :=
  0 < e ∧ l < 0 ∨ ∃ i < j, Γ.leg i = Γ.leg j

/-- **Differentials with the residue `1` at the marked point of one disc** and `0` at the other free
ones, chosen naturally and continuously for all fixed maps with a numbered graph. -/
theorem exists_discForm {l : ℤ} {j : Fin h} (hj : IsFreeDisc Γ l j) :
    ∃ σ : ∀ A : AssembledMap Γ m, markForms A.map.curve.node A.map.toFun (-l) (discMarks A.map),
      (∀ A : AssembledMap Γ m, A.discResidue (-l) j (σ A) = 1 ∧
        ∀ i, IsFreeDisc Γ l i → i ≠ j → A.discResidue (-l) i (σ A) = 0) ∧
      (∀ (A : AssembledMap Γ m) t w, A.markAction t w (-l) (σ A) = w • σ A) ∧
      (∀ {A A' : AssembledMap Γ m} (I : A.Iso A'), I.isIso.pullMarkForms (-l) (σ A') = σ A) ∧
      ∀ {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
        {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier},
        (∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (φ v)) →
          TendsToMarkForm φ (fun k => σ (D k)) (σ A) := by
  classical
  set x : Fin e × Bool ⊕ Fin (h + n) := .inr (j.castAdd n)
  have hx : slotVertex Γ m x = .inl (Γ.leg j) := by simp [x, slotVertex]
  -- the place that balances the residue
  obtain ⟨x', hne, hx', hfree⟩ : ∃ x', x ≠ x' ∧ slotVertex Γ m x' = slotVertex Γ m x ∧
      ((∃ k, x' = .inl (k, false)) ∧ l < 0 ∨
        ∃ i : Fin h, x' = .inr (i.castAdd n) ∧ ¬ IsFreeDisc Γ l i) := by
    by_cases h0 : 0 < e ∧ l < 0
    · obtain ⟨⟨k, s⟩, hs⟩ := exists_slotVertex_eq (Γ := Γ) (m := m) ⟨0, h0.1⟩ (slotVertex Γ m x)
      obtain rfl : s = false := (isRight_slotVertex (Γ := Γ) (m := m) (k, s)).symm.trans
        (congrArg Sum.isRight (hs.trans hx))
      exact ⟨_, Sum.inr_ne_inl, hs, .inl ⟨⟨k, rfl⟩, h0.2⟩⟩
    · obtain ⟨i, hi, hij⟩ := hj.resolve_left h0
      obtain ⟨i₀, hi₀, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin h))
        {i | Γ.leg i = Γ.leg j} ⟨i, hij⟩
      refine ⟨.inr (i₀.castAdd n), fun h => ?_, ?_, .inr ⟨i₀, rfl, fun h => ?_⟩⟩
      · obtain rfl := Fin.castAdd_injective _ _ (Sum.inr_injective h)
        exact hmin i hij hi
      · rw [hx, ← hi₀]
        simp [slotVertex]
      · obtain ⟨i', h1, h2⟩ := h.resolve_left h0
        exact hmin i' (h2.trans hi₀) h1
  let c (k : Fin e) : ℂ := if x' = .inl (k, false) then 1 else 0
  have hc {k : Fin e} (hk : c k ≠ 0) : x' = .inl (k, false) := by
    by_contra h
    exact hk (if_neg h)
  have hl : c = 0 ∨ 0 < -l := hfree.symm.imp (fun ⟨i, hi, _⟩ => funext fun k =>
    if_neg fun h => Sum.inr_ne_inl (hi.symm.trans h)) fun h => neg_pos.2 h.2
  have hpt {k : Fin e} (hk : c k ≠ 0) : Γ.leg j = (Γ.ends k).1 :=
    Sum.inl_injective (hx.symm.trans (hx'.symm.trans (congrArg _ (hc hk))))
  have hp (v) (y : Fin (numPoints Γ m v)) (hy : (slots Γ m v)[(y : ℕ)]? = some x ∨
      (slots Γ m v)[(y : ℕ)]? = some x') : y ∈ poleMarks Γ m v := by
    refine mem_poleMarks.2 ?_
    obtain hy | hy := hy
    · exact .inr ⟨j, hy⟩
    · obtain ⟨⟨k, rfl⟩, -⟩ | ⟨i, rfl, -⟩ := hfree
      exacts [.inl (mem_endMarks.2 ⟨_, hy⟩), .inr ⟨i, hy⟩]
  choose τ t0 t1 t2 t3 using fun v : {v // ¬ IsPoint Γ m v} => exists_slotForms hne hx' v.2 (hp v)
  choose σ s1 s2 using fun A : AssembledMap Γ m =>
    A.exists_markForm (l := -l) (fun v => τ v (A.part v)) c hl
      (fun v y s hs => by
        convert t1 v (A.part v) y _ hs using 1
        rw [if_neg Sum.inl_ne_inr]
        obtain ⟨k, _ | _⟩ := s
        · simp only [Bool.false_eq_true, if_false, c, eq_comm (a := x')]
          split_ifs <;> simp
        · rw [if_pos rfl, if_neg]
          rintro rfl
          obtain ⟨⟨k', hk'⟩, -⟩ | ⟨i, hi, -⟩ := hfree
          exacts [by simp at hk', Sum.inl_ne_inr hi])
      fun k hk _ => ⟨j, hpt hk⟩
  -- the residues
  have hr (A : AssembledMap Γ m) (i : Fin h) : A.discResidue (-l) i (σ A) =
      if .inr (i.castAdd n) = x then 1 else if .inr (i.castAdd n) = x' then -1 else 0 := by
    by_cases hv : IsPoint Γ m (slotVertex Γ m (.inr (i.castAdd n)))
    · obtain ⟨⟨k, s⟩, hs⟩ := A.isAssembly.exists_slotVertex_eq hv
      obtain rfl : s = false := (isRight_slotVertex (Γ := Γ) (m := m) (k, s)).symm.trans
        ((congrArg Sum.isRight hs).trans (by simp [slotVertex]))
      rw [A.discResidue_eq_coeff (σ A) hv hs (p := Polynomial.C (c k)) fun z hz => by
        rw [s2 A k z hz, Polynomial.eval_C], Polynomial.coeff_C_zero]
      by_cases hij : .inr (i.castAdd n) = x
      · rw [if_pos hij]
        refine if_pos ((eq_or_eq_of_isPoint hv rfl hs (hx'.trans (congrArg _ hij.symm))
          Sum.inr_ne_inl).resolve_left fun h => hne (hij.symm.trans h.symm))
      · have h1 : slotVertex Γ m x ≠ slotVertex Γ m (.inr (i.castAdd n)) := fun h =>
          (eq_or_eq_of_isPoint hv rfl hs h Sum.inr_ne_inl).elim (fun h => hij h.symm)
            fun h => Sum.inr_ne_inl h
        rw [if_neg hij, if_neg fun h => h1 (hx'.symm.trans (congrArg _ h.symm))]
        exact if_neg fun h => h1 (hx'.symm.trans ((congrArg _ h).trans hs))
    · obtain ⟨y, hy, hiy⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inr (i.castAdd n))
      rw [A.isAssembly.length_slots _ hv] at hy
      have h1 := A.hasSimpleResidue_pullForm_curve (σ A) hv (y := ⟨y, hy⟩) hiy
      rw [s1 A ⟨_, hv⟩] at h1
      exact h1.unique (t1 ⟨_, hv⟩ (A.part _) ⟨y, hy⟩ _ hiy)
  refine ⟨σ, fun A => ⟨(hr A j).trans (if_pos rfl), fun i hi hij => (hr A i).trans ?_⟩,
    fun A t w => ?_, fun {A A'} I => ?_, fun {A D φ} H => ?_⟩
  · rw [if_neg fun h => hij (Fin.castAdd_injective _ _ (Sum.inr_injective h)), if_neg]
    rintro rfl
    obtain ⟨⟨k, hk⟩, -⟩ | ⟨i', hi', h1⟩ := hfree
    · exact Sum.inr_ne_inl hk
    · exact h1 (Fin.castAdd_injective _ _ (Sum.inr_injective hi') ▸ hi)
  · refine A.markAction_eq_smul t w (σ A) c (s2 A) fun v hv hv' x _ => ?_
    rw [s1 A ⟨v, hv⟩, t0 ⟨v, hv⟩]
    · rfl
    · rintro rfl
      rw [hx] at hv'
      exact Bool.false_ne_true hv'
  · have h1 {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
        {i : X → A.map.curve.carrier} (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (b : Bool) :
        pullForm i ((I.isIso.pullMarkForms (-l) (σ A')).1 b) =
          pullForm (I.domain.toEquiv ∘ i) ((σ A').1 b) :=
      (pullForm_comp hi I.domain.mdifferentiable_toFun ((σ A').2.1 b)).symm
    refine AssembledMap.markForms_ext (fun v hv y _ => ?_) fun k z hz => ?_
    · rw [h1 (A.isAssembly.curve v hv).1, s1 A ⟨v, hv⟩, show I.domain.toEquiv ∘ A.curve v =
        A'.curve v ∘ (I.part v).toEquiv from funext (I.domain_curve v hv),
        pullForm_comp (h := (I.part v).toEquiv) (I.part v).mdifferentiable_toFun
          (A'.isAssembly.curve v hv).1 ((σ A').2.1 _), s1 A' ⟨v, hv⟩]
      exact congrFun (congrFun (congrArg Subtype.val
        (t2 ⟨v, hv⟩ (biholSymm (I.part v)) (I.isNodalIso v).symm)) _) _
    · rw [h1 (A.isAssembly.cover k).1, show I.domain.toEquiv ∘ A.cover k = A'.cover k from
        funext (I.domain_cover k), s2 A' k z hz, s2 A k z hz]
  · refine ⟨fun v hv => ?_, fun k z hz => ?_⟩
    · simp only [s1 _ ⟨v, hv⟩]
      exact t3 ⟨v, hv⟩ (H v)
    · simp only [s2 _ k z hz, tendsto_const_nhds]

end GromovWitten.FixedMaps
