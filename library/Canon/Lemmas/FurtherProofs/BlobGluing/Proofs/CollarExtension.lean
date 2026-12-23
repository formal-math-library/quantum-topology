import Canon.Lemmas.FurtherProofs.BlobGluing.SideFields
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.SlidFields
import Canon.Lemmas.StatementNotions.PLUnion.ProductFields
import Canon.Lemmas.StatementNotions.PLSkeinModule.Relations

/-!
# Attaching a collar

Attaching an external collar to a part of the boundary of a manifold, with the product field on it,
is a quasi-isomorphism of blob complexes.

The collar on the part, followed by a cylinder on the rest of the boundary, is a collar on the whole
boundary.  This gives a left inverse on homology, and the same for the longer manifold gives a right
inverse.

## Main results

* `FurtherProofs.BlobGluing.exists_quasiIso_collar_unit`
-/

open Set PLTopology CategoryTheory PLBlob HomologicalComplex Finsupp

universe w

noncomputable section

namespace PLBlob.BoundaryPart

variable {k : ℕ} {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y)

theorem slide_incl (v : p.collar .unit 0 (.inl rfl)) :
    p.slide ((externalCollar _ .unit).incl
      (p.collarIncl (OneBall.subset_left zero_lt_one one_lt_two) v)) =
        (externalCollar _ (.mk two_pos)).incl v := by
  have key {N : ℕ} {w : Fin (N + 1) → ℝ} (h : w 0 ≤ 1) :
      (Fin.cons ((Fin.cons 0 w : Fin (N + 1 + 1) → ℝ) 0 + slideShift (Fin.cons 0 w))
        (Fin.cons ((Fin.cons 0 w : Fin (N + 1 + 1) → ℝ) 1 - slideShift (Fin.cons 0 w))
          (Fin.tail w)) : Fin (N + 1 + 1) → ℝ) = Fin.cons 0 w := by
    have h0 : slideShift (Fin.cons 0 w) = 0 := by
      rw [slideShift, Fin.cons_zero, Fin.cons_one, max_eq_left]
      exact min_le_of_right_le (by linarith)
    rw [h0, add_zero, sub_zero, Fin.cons_zero, Fin.cons_one, Fin.cons_self_tail]
  exact Subtype.ext (key (height_mem v.2).2)

end PLBlob.BoundaryPart

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : LocalRelations S K)
  {M : Manifold (n + 1)} {Y : Manifold n} (p : BoundaryPart M Y)

/-- Attaching a collar to a part of the boundary, with the product field on it. -/
theorem exists_isExtension_base (J : OneBall) {b : S.Field M.boundary} {x : S.Field Y}
    (hx : S.Restricts p.incl b x) : ∃ φ : S.Field M → S.Field (p.collar J J.1.fst (.inl rfl)),
      IsExtension S (p.base J (.inl rfl)) b φ ∧ ∀ y, S.bd y = b →
        ∃ z, S.Restricts (Y.cylinderProj J) x z ∧
          S.Restricts (p.collarCylinder J (.inl rfl)) (φ y) z := by
  have hW (y : S.Field M) : Nonempty (S.Field (p.collar J J.1.fst (.inl rfl))) := by
    obtain ⟨R, ρ, hρ, hρi, hρr⟩ :=
      p.rest.exists_side_union J (m := ⟨_, left_mem_Icc.2 J.2.le⟩) (.inl rfl)
    obtain ⟨_, _, -, h⟩ := p.exists_isCover_toWhole J hρ hρi hρr
    obtain ⟨ε, -⟩ := exists_homeo_withCollar M J
    exact S.nonempty_field_of_isPart (isPart_of_isCover h) (S.map ε.symm y)
  obtain ⟨e, he, h⟩ := p.exists_isCover_base J
  obtain ⟨z, hz⟩ := S.exists_restricts_product n.lt_succ_self (.inl (Y.isProduct_cylinderProj J)) x
  have hzx : S.Restricts (Y.cylinderStart J) z x := S.restricts_of_comp (Y.isPL_cylinderStart _) hz
    (S.restricts_id x : S.Restricts (Y.cylinderProj J ∘ Y.cylinderStart J) x x)
  obtain ⟨φ, hφ, hφz⟩ := exists_isExtension_of_isCover h hW hx (he ▸ hzx)
  exact ⟨φ, hφ, fun y hy => ⟨z, hz, hφz y hy⟩⟩

/-- Attaching a collar to a part of the boundary is an isomorphism on homology. -/
theorem isIso_homologyMap_base {b : S.Field M.boundary} {r : S.Field p.rest} {x : S.Field Y}
    {d : S.Field Y.bdry} (hr : S.Restricts p.restIncl b r) (hx : S.Restricts p.incl b x)
    {b₁ : S.Field (p.collar .unit 0 (.inl rfl)).boundary}
    (hb₁ : b₁ ∈ S.boundaryConditions .unit (p.collarRest .unit (.inl rfl))
      (p.collarCylinder .unit (.inl rfl) ∘ Y.cylinderEnd .unit)
      (p.collarCylinder .unit (.inl rfl) ∘ Y.cylinderSide .unit) r x d)
    {α : S.Field M → S.Field (p.collar .unit 0 (.inl rfl))}
    (hα : IsExtension S (p.base .unit (.inl rfl)) b α) (hαb : ∀ y, S.bd y = b → S.bd (α y) = b₁)
    (hαz : ∀ y, S.bd y = b → ∃ z, S.Restricts (Y.cylinderProj .unit) x z ∧
      S.Restricts (p.collarCylinder .unit (.inl rfl)) (α y) z)
    {v₀ : S.Field (p.collar .unit 0 (.inl rfl))} (hv₀ : S.bd v₀ = b₁) (q : ℕ) :
    IsIso (homologyMap (hα.hom U hαb) q) := by
  -- the cylinder on the rest of the boundary
  obtain ⟨R, ρ, hρ, hρi, hρr⟩ := p.rest.exists_side_union .unit
    (m := ⟨_, left_mem_Icc.2 OneBall.unit.2.le⟩) (.inl rfl)
  obtain ⟨ι, hι, hιr, hιp⟩ := p.exists_corner
  have hι' : ∀ y, p.restIncl (ι y) = p.incl (Y.bdryIncl y) := fun y => (hιp _ _).2 ⟨y, rfl, rfl⟩
  obtain ⟨zr, hzr⟩ :=
    S.exists_restricts_product n.lt_succ_self (.inl (p.rest.isProduct_cylinderProj .unit)) r
  obtain ⟨dr, hdr⟩ := SystemOfFields.exists_restricts_bdryIncl r
  obtain ⟨u, hu⟩ :=
    SystemOfFields.exists_restricts_end_side hρ hρi (.inl rfl) hρr (by omega) hdr hzr
  have hside {v} (hv : S.bd v = b₁) {j : R → p.collar .unit 0 (.inl rfl)}
      (hj : ∀ z, p.toWhole .unit (j z) = p.restCylinder .unit (ρ z)) : S.Restricts j v u :=
    (SystemOfFields.isBoundaryCover_right p hι').restricts_rest_side hρ hρi hzr hu hι' (.inl rfl)
      (fun _ => rfl) hρr (hv ▸ hb₁) fun z => congrArg Subtype.val (hj z)
  obtain ⟨e₃, e₃', he₃', h₃⟩ := p.exists_isCover_toWhole .unit hρ hρi hρr
  have hu₃ : S.Restricts e₃ b₁ u := hv₀ ▸ (S.restricts_incl_comp_iff h₃.isPL_seam_left).1
    (hside hv₀ fun z => (h₃.apply_eq z).trans (congrArg _ (congrFun he₃' z)))
  obtain ⟨β, hβ, hβz⟩ := exists_isExtension_of_bd_eq h₃ hv₀ hu₃ (he₃'.symm ▸ hu)
  have hβb : ∀ v, S.bd v = b₁ → S.bd (β v) = S.bd (β v₀) := fun v hv =>
    (hβ.sameOutside v v₀ hv hv₀).bd_eq
  -- the collar on the whole boundary of `M`
  obtain ⟨T, hT, hTz⟩ := exists_isExtension_base (BoundaryPart.whole M) .unit (S.restricts_id b)
  have hTM : ∀ y, S.bd y = b → β (α y) = T y := fun y hy => by
    obtain ⟨zx, hzx, hzx'⟩ := hαz y hy
    obtain ⟨c, hc, hc'⟩ := hTz y hy
    have h1 := hβ.restricts _ (hαb y hy)
    refine SystemOfFields.eq_of_restricts₃ (f₁ := p.toWhole .unit ∘ p.base .unit (.inl rfl))
      (f₂ := p.toWhole .unit ∘ p.collarCylinder .unit (.inl rfl)) (f₃ := p.restCylinder .unit)
      (fun w => ?_) (S.restricts_comp h1 (hα.restricts y hy)) (S.restricts_comp h1 hzx')
      (hβz _ (hαb y hy)) (hT.restricts y hy) ?_ ?_
    · rcases h₃.mem_or_mem w with ⟨v, rfl⟩ | h
      · exact ((p.exists_isCover_base .unit).choose_spec.2.mem_or_mem v).imp
          (fun ⟨m, hm⟩ => ⟨m, congrArg _ hm⟩) fun ⟨m, hm⟩ => .inl ⟨m, congrArg _ hm⟩
      · exact .inr (.inr h)
    · exact SystemOfFields.restricts_of_collarProj_eq hc hc'
        (h₃.isPL_left.comp (p.isPL_collarCylinder _ _)) (fun _ => rfl) (S.restricts_comp hx hzx)
    · exact SystemOfFields.restricts_of_collarProj_eq hc hc' h₃.isPL_right (fun _ => rfl)
        (S.restricts_comp hr hzr)
  have hTb : ∀ y, S.bd y = b → S.bd (T y) = S.bd (β v₀) := fun y hy =>
    hTM y hy ▸ hβb _ (hαb y hy)
  obtain ⟨hv₀r, hv₀x, -⟩ := (SystemOfFields.bd_mem_collar_right_iff p).1 (hv₀ ▸ hb₁)
  have hend : S.RestrictsBd (collarMap M .unit ∘ M.boundary.cylinderEnd .unit) (S.bd (β v₀)) b := by
    obtain ⟨e, he⟩ := exists_homeo_withCollar M .unit
    have h1 : e.symm ∘ M.incl = collarMap M .unit ∘ M.boundary.cylinderEnd .unit :=
      funext fun y => (congrArg e.symm (he y)).symm.trans (e.symm_apply_apply _)
    have h2 := h1 ▸ S.restricts_comp (S.restricts_map_symm e (β v₀)) (S.restricts_bd _)
    have h3 : S.bd (S.map e (β v₀)) = b := by
      have h3 : S.Restricts (p.rest.cylinderEnd .unit) zr r := S.restricts_of_comp
        (p.rest.isPL_cylinderEnd _) hzr (S.restricts_id r :
          S.Restricts (p.rest.cylinderProj .unit ∘ p.rest.cylinderEnd .unit) r r)
      exact SystemOfFields.eq_of_restricts₂ (fun w => (p.mem_or_mem w).symm)
        (S.restricts_of_comp p.isPL_incl h2 (S.restricts_comp (hβ.restricts v₀ hv₀) hv₀x :))
        (S.restricts_of_comp p.isPL_restIncl h2 (S.restricts_comp (hβz v₀ hv₀) h3 :)) hx hr
    exact (SystemOfFields.restrictsBd_bd_iff (((BoundaryPart.whole M).isPL_collarCylinder _ _).comp
      (M.boundary.isPL_cylinderEnd _))).2 ⟨fun y => mem_range_withCollar_incl.2 ⟨y, rfl⟩, h3 ▸ h2⟩
  have hiso : IsIso (homologyMap (hα.hom U hαb ≫ hβ.hom U hβb) q) := by
    rw [hom_comp_hom hα hβ hT U hαb hβb hTb rfl hTM]
    exact isIso_homologyMap_withCollar U hT hTz hTb hend q
  -- the longer collar on `Y`
  obtain ⟨e₁, e₁', he₁, he₁', h₁⟩ := p.exists_isCover_collar_right zero_lt_one one_lt_two
  obtain ⟨zE, hzE⟩ := S.exists_restricts_product n.lt_succ_self
    (.inl (Y.isProduct_cylinderProj (.mk one_lt_two))) x
  have hzEx : S.Restricts (Y.cylinderStart (.mk one_lt_two)) zE x :=
    S.restricts_of_comp (Y.isPL_cylinderStart _) hzE
      (S.restricts_id x : S.Restricts (Y.cylinderProj _ ∘ Y.cylinderStart (.mk one_lt_two)) x x)
  rw [← he₁] at hv₀x
  obtain ⟨τ, hτ, hτz⟩ := exists_isExtension_of_bd_eq h₁ hv₀
    (hv₀ ▸ (S.restricts_incl_comp_iff h₁.isPL_seam_left).1 hv₀x) (he₁'.symm ▸ hzEx)
  have hτb : ∀ v, S.bd v = b₁ → S.bd (τ v) = S.bd (τ v₀) := fun v hv =>
    (hτ.sameOutside v v₀ hv hv₀).bd_eq
  let V₂ := p.collar (.mk two_pos) 0 (.inl rfl)
  obtain ⟨T₂, hT₂, hT₂z⟩ := exists_isExtension_base (BoundaryPart.whole V₂) .unit
    (S.restricts_id (S.bd (τ v₀)))
  have hT₂b : ∀ w, S.bd w = S.bd (τ v₀) → S.bd (T₂ w) = S.bd (T₂ (τ v₀)) := fun w hw =>
    (hT₂.sameOutside w _ hw rfl).bd_eq
  obtain ⟨c₂, hc₂, hc₂'⟩ := hT₂z _ rfl
  obtain ⟨ε, hε, Hε⟩ := exists_homeo_homologyMap U V₂ (S.bd (τ v₀)) .unit
  have hεb : S.map ε.boundary (S.bd (T₂ (τ v₀))) = S.bd (τ v₀) := by
    have h1 : S.Restricts (collarMap V₂ .unit ∘ V₂.boundary.cylinderEnd .unit) (T₂ (τ v₀))
        (S.bd (τ v₀)) := SystemOfFields.restricts_of_collarProj_eq hc₂ hc₂'
      (((BoundaryPart.whole V₂).isPL_collarCylinder _ _).comp (V₂.boundary.isPL_cylinderEnd _))
      (β := id) (fun _ => rfl) (S.restricts_id _)
    have h2 : ε ∘ collarMap V₂ .unit ∘ V₂.boundary.cylinderEnd .unit = V₂.incl := funext hε
    exact (S.bd_map ε _).symm.trans (S.restricts_incl_iff.1
      (h2 ▸ S.restricts_comp (S.restricts_map ε _) h1))
  have hεb₁ : ∀ w, S.bd w = S.bd (T₂ (τ v₀)) → S.bd (S.map ε w) = S.bd (τ v₀) := fun w hw =>
    (S.bd_map ε w).trans ((congrArg _ hw).trans hεb)
  have hεb₂ : ∀ w, S.bd w = S.bd (τ v₀) → S.bd (S.map ε.symm w) = S.bd (T₂ (τ v₀)) :=
    fun w hw => (S.bd_map ε.symm w).trans ((congrArg _ (hw.trans hεb.symm)).trans
      (S.map_map_symm ε.boundary.symm _))
  -- the cylinder on the rest of the boundary, attached to the longer collar
  obtain ⟨e₄, e₄', he₄, he₄', h₄⟩ := p.exists_isCover_slide hρ hρi hρr
  obtain rfl : e₄' = e₃' := (Manifold.incl_injective _).comp_left (he₄'.trans he₃'.symm)
  choose β₄ hβ₄ using fun z => mem_range_withCollar_incl.1 ⟨e₄ z, rfl⟩
  have hfoot (z : R) : V₂.incl (β₄ z) = p.collarIncl (OneBall.subset_left zero_lt_one one_lt_two)
      (Manifold.incl _ (e₃ z)) := Subtype.ext <| by
    exact (congrArg (fun w : withCollar V₂ .unit => Fin.tail w.1) (hβ₄ z)).trans
      ((congrArg (fun w => Fin.tail w) (he₄ z)).trans
        ((congrArg (fun q => (p.restCylinder .unit q).1) (congrFun he₃' z)).symm.trans
          (congrArg Subtype.val (h₃.apply_eq z)).symm))
  have hβ₄PL : IsPL β₄ := isPL_of_comp_injective V₂.isPL_incl V₂.incl_injective
    ((funext hfoot : V₂.incl ∘ β₄ = _) ▸
      (p.isPL_collarIncl _).comp ((Manifold.isPL_incl _).comp h₃.isPL_seam_left))
  have hu₂ : S.Restricts β₄ (S.bd (τ v₀)) u := (S.restricts_incl_comp_iff hβ₄PL).1
    ((funext hfoot : V₂.incl ∘ β₄ = _) ▸ S.restricts_comp (hτ.restricts v₀ hv₀)
      (S.restricts_comp (S.restricts_bd v₀) (hv₀ ▸ hu₃)))
  have hu₄ : S.Restricts e₄ (S.bd (T₂ (τ v₀))) u := (S.restricts_incl_comp_iff h₄.isPL_seam_left).1
    (SystemOfFields.restricts_of_collarProj_eq hc₂ hc₂'
      ((Manifold.isPL_incl _).comp h₄.isPL_seam_left) (β := β₄)
      (fun z => (congrArg BoundaryPart.collarProj (hβ₄ z)).symm) hu₂)
  obtain ⟨σ, hσ, hσz⟩ := exists_isExtension_of_bd_eq h₄ rfl hu₄ (he₄'.symm ▸ hu)
  have hσb : ∀ w, S.bd w = S.bd (T₂ (τ v₀)) → S.bd (σ w) = S.bd (σ (T₂ (τ v₀))) := fun w hw =>
    (hσ.sameOutside w _ hw rfl).bd_eq
  obtain ⟨κ, e₅, hκi, hκj, he₅, hκ⟩ := h₁.exists_assoc (h₄.comp_homeo ε.symm) h₃
    (fun z => (congrArg ε (hβ₄ z)).symm.trans ((hε _).trans (hfoot z))) fun y =>
      mem_range_withCollar_incl.2
        ⟨p.incl y, (congrArg (p.toWhole .unit) (congrFun he₁ y)).symm⟩
  have hx₅ : S.Restricts e₅ (S.bd (β v₀)) x := (S.restricts_incl_comp_iff hκ.isPL_seam_left).1
    (he₅ ▸ S.restricts_comp (hβ.restricts v₀ hv₀) hv₀x)
  obtain ⟨γ, hγ, hγz⟩ := exists_isExtension_of_bd_eq hκ rfl hx₅ (he₁'.symm ▸ hzEx)
  have hγσ : ∀ v, S.bd v = b₁ → γ (β v) = σ (S.map ε.symm (τ v)) := fun v hv => by
    have h6 := hγ.restricts (β v) (hβb v hv)
    have h7 := hεb₂ _ (hτb v hv)
    have h8 : S.Restricts (p.slide ∘ ε.symm) (σ (S.map ε.symm (τ v))) (τ v) :=
      S.restricts_comp (hσ.restricts _ h7) (S.restricts_map ε.symm (τ v))
    refine SystemOfFields.eq_of_restricts₃ (f₁ := κ ∘ p.toWhole .unit)
      (f₂ := κ ∘ p.restCylinder .unit) (f₃ := (p.slide ∘ ε.symm) ∘ p.collarCylinder _ _ ∘ _)
      (fun w => ?_) (S.restricts_comp h6 (hβ.restricts v hv)) (S.restricts_comp h6 (hβz v hv))
      (hγz _ (hβb v hv)) (hκi ▸ S.restricts_comp h8 (hτ.restricts v hv)) (hκj ▸ hσz _ h7)
      (S.restricts_comp h8 (hτz v hv))
    rcases hκ.mem_or_mem w with ⟨w, rfl⟩ | h
    · exact (h₃.mem_or_mem w).imp (fun ⟨v, hv⟩ => ⟨v, congrArg κ hv⟩)
        fun ⟨v, hv⟩ => .inl ⟨v, congrArg κ hv⟩
    · exact .inr (.inr h)
  have hγb : ∀ w, S.bd w = S.bd (β v₀) → S.bd (γ w) = S.bd (σ (T₂ (τ v₀))) := fun w hw =>
    (hγ.sameOutside w _ hw rfl).bd_eq.trans
      ((congrArg S.bd (hγσ v₀ hv₀)).trans (hσb _ (hεb₂ _ rfl)))
  -- the collar of double height on the whole boundary of `V₁`
  let V₁ := p.collar .unit 0 (.inl rfl)
  obtain ⟨T₁, hT₁, hT₁z⟩ := exists_isExtension_base (BoundaryPart.whole V₁) (.mk two_pos)
    (S.restricts_id b₁)
  have hσT : ∀ v, S.bd v = b₁ → σ (T₂ (τ v)) = T₁ v := fun v hv => by
    obtain ⟨c₁, hc₁, hc₁'⟩ := hT₁z v hv
    obtain ⟨c₃, hc₃, hc₃'⟩ := hT₂z _ (hτb v hv)
    have h6 := hT₂b _ (hτb v hv)
    exact SystemOfFields.eq_of_slide p (hv ▸ hb₁) (hτ.restricts v hv) hzE (hτz v hv)
      (hT₂.restricts _ (hτb v hv)) ((hτb v hv).symm ▸ hc₃) hc₃' (hσ.restricts _ h6) hzr (hσz _ h6)
      (hT₁.restricts v hv) (hv.symm ▸ hc₁) hc₁'
  have hT₁b : ∀ v, S.bd v = b₁ → S.bd (T₁ v) = S.bd (σ (T₂ (τ v₀))) := fun v hv =>
    (congrArg S.bd (hσT v hv)).symm.trans (hσb _ (hT₂b _ (hτb v hv)))
  have hend₁ : S.RestrictsBd (collarMap V₁ (.mk two_pos) ∘ V₁.boundary.cylinderEnd (.mk two_pos))
      (S.bd (σ (T₂ (τ v₀)))) b₁ := by
    obtain ⟨c, hc, hc'⟩ := hT₁z v₀ hv₀
    have hPL := ((BoundaryPart.whole V₁).isPL_collarCylinder (.mk two_pos) (.inl rfl)).comp
      (V₁.boundary.isPL_cylinderEnd _)
    exact (SystemOfFields.restrictsBd_bd_iff hPL).2
      ⟨fun y => mem_range_withCollar_incl.2 ⟨y, rfl⟩, hσT v₀ hv₀ ▸
        SystemOfFields.restricts_of_collarProj_eq hc hc' hPL (β := id) (fun _ => rfl)
          (S.restricts_id b₁)⟩
  have hςb : ∀ w, S.bd w = S.bd (τ v₀) → S.bd (σ (S.map ε.symm w)) = S.bd (σ (T₂ (τ v₀))) :=
    fun w hw => hσb _ (hεb₂ w hw)
  have hγb' : ∀ v, S.bd v = b₁ → S.bd (γ (β v)) = S.bd (σ (T₂ (τ v₀))) := fun v hv =>
    hγb _ (hβb v hv)
  -- all maps on homology
  refine isIso_homologyMap_of_comp (β := hβ.hom U hβb) (γ := hγ.hom U hγb) (τ := hτ.hom U hτb)
    (t := hT₂.hom U hT₂b) (e' := (isExtension_map ε.symm _).hom U hεb₂) (s := hσ.hom U hσb)
    (e := (isExtension_map ε _).hom U hεb₁) hiso ?_ ?_ (Hε hT₂ hT₂b hεb₁ hT₂z q)
    (hom_map_comp_symm ε U hεb₁ hεb₂)
  · have h1 := hom_comp_hom hT₂ hσ (hT₂.comp hσ hT₂b) U hT₂b hσb
      (fun w hw => hσb _ (hT₂b w hw)) rfl fun _ _ => rfl
    have h2 := hom_comp_hom hτ (hT₂.comp hσ hT₂b) hT₁ U hτb (fun w hw => hσb _ (hT₂b w hw)) hT₁b
      (funext p.slide_incl) hσT
    have h3 := (congrArg (hτ.hom U hτb ≫ ·) h1).trans h2
    exact h3 ▸ isIso_homologyMap_withCollar U hT₁ hT₁z hT₁b hend₁ q
  · have h1 := hom_comp_hom (isExtension_map ε.symm _) hσ ((isExtension_map ε.symm _).comp hσ hεb₂)
      U hεb₂ hσb hςb rfl fun _ _ => rfl
    have h2 := hom_comp_hom hτ ((isExtension_map ε.symm _).comp hσ hεb₂) (hβ.comp hγ hβb) U hτb hςb
      hγb' hκi.symm fun v hv => (hγσ v hv).symm
    exact (hom_comp_hom hβ hγ (hβ.comp hγ hβb) U hβb hγb hγb' rfl fun _ _ => rfl).trans
      ((congrArg (hτ.hom U hτb ≫ ·) h1).trans h2).symm

/-- The blob complex for a boundary condition that no field satisfies. -/
theorem exactAt_of_forall_ne {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K]
    (U : LocalRelations S K) {V : Manifold (n + 1)} {b : S.Field V.boundary}
    (h : ∀ x, S.bd x ≠ b) (q : ℕ) : (U.blobComplex {b}).ExactAt q := by
  refine ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_of_iff_subsingleton.2
    ⟨fun z z' => chainsToSets_injective U {b} (names V) q ?_⟩)
  refine sub_eq_zero.1 ((map_sub _ z z').symm.trans (map_eq_of_mem_chainsOn (f := LinearMap.id)
    (g := 0) (Q := {B | B.card = q})
    (V := (blobCuts U (names V)).labels {x | S.bd x ∈ ({b} : Set _)}) (fun B _ u hu => ?_) ?_))
  · obtain rfl : u = 0 := support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun x hx =>
      h x ((Cuts.mem_labels.1 hu).1 x hx).1)
    simp
  · rw [← range_chainsToSets]
    exact LinearMap.mem_range_self _ _

/-- **Attaching a collar** to a part of the boundary, with the product field on it, is a
quasi-isomorphism. -/
theorem exists_quasiIso_collar_unit {b : S.Field M.boundary} {r : S.Field p.rest} {x : S.Field Y}
    {d : S.Field Y.bdry} (hr : S.Restricts p.restIncl b r) (hx : S.Restricts p.incl b x)
    (hd : S.Restricts Y.bdryIncl x d)
    {b' : S.Field (p.collar .unit OneBall.unit.1.fst (.inl rfl)).boundary}
    (hb' : b' ∈ S.boundaryConditions .unit (p.collarRest .unit (.inl rfl))
      (p.collarCylinder .unit (.inl rfl) ∘ Y.cylinderEnd .unit)
      (p.collarCylinder .unit (.inl rfl) ∘ Y.cylinderSide .unit) r x d) :
    ∃ (φ : S.Field M → S.Field (p.collar .unit OneBall.unit.1.fst (.inl rfl)))
      (h : IsExtension S (p.base .unit (.inl rfl)) b φ) (hb : ∀ y, S.bd y = b → S.bd (φ y) = b'),
        (∀ y, S.bd y = b → ∃ z, S.Restricts (Y.cylinderProj .unit) x z ∧
          S.Restricts (p.collarCylinder .unit (.inl rfl)) (φ y) z) ∧ QuasiIso (h.hom U hb) := by
  obtain ⟨φ, hφ, hφz⟩ := exists_isExtension_base p .unit hx
  have hb : ∀ y, S.bd y = b → S.bd (φ y) = b' := fun y hy => by
    obtain ⟨z, hz, hz'⟩ := hφz y hy
    obtain ⟨zd, hzd⟩ := S.exists_restricts_product (by omega : n - 1 < n + 1)
      (.inl (Y.bdry.isProduct_cylinderProj .unit)) d
    refine SystemOfFields.subsingleton_boundaryConditions
      (fun q hq => p.mem_range_collar_right_incl.1 hq) r x d
      ((SystemOfFields.bd_mem_collar_right_iff p).2 ⟨?_, ?_, zd, hzd, ?_⟩) hb'
    · exact S.restricts_comp (hφ.restricts y hy)
        (S.restricts_comp (S.restricts_bd y) (hy.symm ▸ hr))
    · exact S.restricts_comp hz' (S.restricts_of_comp (Y.isPL_cylinderEnd _) hz
        (S.restricts_id x : S.Restricts (Y.cylinderProj .unit ∘ Y.cylinderEnd .unit) x x))
    · exact S.restricts_comp hz'
        (S.restricts_of_comp (Y.isPL_cylinderSide _) hz (S.restricts_comp hd hzd :))
  refine ⟨φ, hφ, hb, hφz, ⟨fun q => ?_⟩⟩
  by_cases h : ∃ v, S.bd v = b'
  · obtain ⟨v, hv⟩ := h
    exact (quasiIsoAt_iff_isIso_homologyMap _ q).2
      (isIso_homologyMap_base U p hr hx hb' hφ hb hφz hv q)
  · push Not at h
    exact (quasiIsoAt_iff_exactAt _ q (exactAt_of_forall_ne U (fun y hy => h _ (hb y hy)) q)).2
      (exactAt_of_forall_ne U h q)

end FurtherProofs.BlobGluing

end
