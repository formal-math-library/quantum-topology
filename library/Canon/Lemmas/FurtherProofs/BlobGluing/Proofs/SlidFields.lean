import Canon.Lemmas.FurtherProofs.BlobGluing.AgreeingFields
import Canon.Lemmas.FurtherProofs.BlobGluing.CollarSlide
import Canon.Lemmas.FurtherProofs.BlobGluing.SideFields
import Canon.Lemmas.FurtherProofs.BlobGluing.StrictLaws
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.CollarMaps

/-!
# Fields on slid collars

Let `V` be a manifold `M` with a collar on a part `Y` of the boundary.  A field on `V` can be
extended over a collar on the boundary of `V`.  One can also first extend it over a longer collar on
`Y`, and then over a collar on the whole boundary.  With product fields on the collars, the results
agree.

## Main results

* `PLBlob.SystemOfFields.eq_of_slide`
-/

open Set PLTopology CategoryTheory

namespace PLBlob.SystemOfFields

open OneBall

variable {n : ℕ} {S : SystemOfFields (n + 1)} {M : Manifold (n + 1)} {Y : Manifold n}

/-- A product field on an external collar, over a part of the boundary. -/
theorem restricts_of_restrictsBd {k : ℕ} {V : Manifold (k + 1)} {J : OneBall}
    {b : S.Field V.boundary} {c : S.Field (V.boundary.cylinder J)}
    (hc : S.Restricts (V.boundary.cylinderProj J) b c) {w : S.Field (withCollar V J)}
    (hw : S.Restricts (collarMap V J) w c) {l m : ℕ} {T : Manifold l} {τ : T → V} {t : S.Field T}
    (hτ : S.RestrictsBd τ b t) {N : Manifold m} {f : N → withCollar V J} (hf : IsPL f) {g : N → T}
    (hfg : ∀ q, BoundaryPart.collarProj (f q) = τ (g q)) {z : S.Field N}
    (hz : S.Restricts g t z) : S.Restricts f w z := by
  obtain ⟨τ', rfl, ht⟩ := hτ
  exact restricts_of_collarProj_eq hc hw hf (β := τ' ∘ g) hfg (S.restricts_comp ht hz)

/-- Product fields on two external collars, over parts of the boundary. -/
theorem agreeOn_of_collarProj {k : ℕ} {V V' : Manifold (k + 1)} {J J' : OneBall}
    {b : S.Field V.boundary} {c : S.Field (V.boundary.cylinder J)}
    (hc : S.Restricts (V.boundary.cylinderProj J) b c) {v : S.Field (withCollar V J)}
    (hv : S.Restricts (collarMap V J) v c) {w w' : S.Field (withCollar V' J')}
    {f : withCollar V J → withCollar V' J'} (hfPL : IsPL f) (hf : S.Restricts f w v)
    {b' : S.Field V'.boundary} {c' : S.Field (V'.boundary.cylinder J')}
    (hc' : S.Restricts (V'.boundary.cylinderProj J') b' c')
    (hw' : S.Restricts (collarMap V' J') w' c') {l m : ℕ} {T : Manifold l} {τ : T → V}
    {t : S.Field T} (hτPL : IsPL τ) (hτ : S.RestrictsBd τ b t) {z : S.Field (T.cylinder J)}
    (hz : S.Restricts (T.cylinderProj J) t z) {T' : Manifold m} {τ' : T' → V'} {t' : S.Field T'}
    (hτ'PL : IsPL τ') (hτ'i : Function.Injective τ') (hτ' : S.RestrictsBd τ' b' t')
    {g : T.cylinder J → T'} (hg : IsPL g → S.Restricts g t' z)
    (hfg : ∀ q (q' : withCollar V J),
      (BoundaryPart.whole V).collarHeight q' = T.cylinderHeight J q →
        BoundaryPart.collarProj q' = τ (T.cylinderProj J q) →
          BoundaryPart.collarProj (f q') = τ' (g q)) :
    S.AgreeOn (l + 1) w w'
      (f '' {q | q ∈ range (collarMap V J) ∧ BoundaryPart.collarProj q ∈ range τ}) := by
  obtain ⟨σ, rfl, hσ⟩ := hτ
  let s (q : T.cylinder J) : V.boundary.cylinder J :=
    Manifold.slice _ (T.cylinderHeight J q) (σ (T.cylinderProj J q))
  have hs : IsPL s := isPL_cons (T.isPL_cylinderHeight J) ((isPL_of_comp_injective V.isPL_incl
    V.incl_injective hτPL).comp (T.isPL_cylinderProj J)) fun _ => rfl
  let i : T.cylinder J → withCollar V J := collarMap V J ∘ s
  have hi : IsPL i := ((BoundaryPart.whole V).isPL_collarCylinder _ _).comp hs
  have hgi : BoundaryPart.collarProj ∘ f ∘ i = τ' ∘ g := funext fun q => hfg q (i q) rfl rfl
  refine ⟨T.cylinder J, f ∘ i, z, ?_, S.restricts_comp hf ?_, ?_⟩
  · rintro _ ⟨_, ⟨⟨q, rfl⟩, y, hy⟩, rfl⟩
    exact ⟨T.slice (Manifold.cylinderHeight _ J q) y, congrArg f (BoundaryPart.collar_ext rfl hy)⟩
  · exact restricts_of_collarProj_eq hc hv hi (β := σ ∘ T.cylinderProj J) (fun _ => rfl)
      (S.restricts_comp hσ hz)
  · exact restricts_of_restrictsBd hc' hw' hτ' (hfPL.comp hi) (congrFun hgi)
      (hg (isPL_of_comp_injective hτ'PL hτ'i
        (hgi ▸ BoundaryPart.isPL_collarProj.comp (hfPL.comp hi))))

/-- Let `V` be `M` with the collar `Y × [0, 1]`, and `v` a field on `V`.  Extend `v` by product
fields over the collar `Y × [0, 2]`, then over a collar on the whole boundary, then over a cylinder
on the rest of the boundary of `M`.  The result is `v` extended by a product field over a collar on
the boundary of `V`. -/
theorem eq_of_slide (p : BoundaryPart M Y) {r : S.Field p.rest} {x : S.Field Y} {d : S.Field Y.bdry}
    {v : S.Field (p.collar .unit 0 (.inl rfl))}
    (hv : S.bd v ∈ S.boundaryConditions .unit (p.collarRest .unit (.inl rfl))
      (p.collarCylinder .unit (.inl rfl) ∘ Y.cylinderEnd .unit)
      (p.collarCylinder .unit (.inl rfl) ∘ Y.cylinderSide .unit) r x d)
    {v₂ : S.Field (p.collar (.mk two_pos) 0 (.inl rfl))}
    (h₁ : S.Restricts (p.collarIncl (subset_left zero_lt_one one_lt_two)) v₂ v)
    {c₁ : S.Field (Y.cylinder (.mk one_lt_two))}
    (hc₁ : S.Restricts (Y.cylinderProj (.mk one_lt_two)) x c₁)
    (h₁' : S.Restricts (p.collarCylinder (.mk two_pos) (.inl rfl) ∘
      Y.cylinderIncl (subset_right zero_lt_one one_lt_two)) v₂ c₁)
    {v₃ : S.Field (withCollar (p.collar (.mk two_pos) 0 (.inl rfl)) .unit)}
    (h₂ : S.Restricts (externalCollar _ .unit).incl v₃ v₂) {c₂}
    (hc₂ : S.Restricts (Manifold.cylinderProj _ .unit) (S.bd v₂) c₂)
    (h₂' : S.Restricts (collarMap _ .unit) v₃ c₂)
    {w w' : S.Field (withCollar (p.collar .unit 0 (.inl rfl)) (.mk two_pos))}
    (h₃ : S.Restricts p.slide w v₃) {c₃ : S.Field (p.rest.cylinder .unit)}
    (hc₃ : S.Restricts (p.rest.cylinderProj .unit) r c₃) (h₃' : S.Restricts p.slideRest w c₃)
    (h₄ : S.Restricts (externalCollar _ (.mk two_pos)).incl w' v) {c₄}
    (hc₄ : S.Restricts (Manifold.cylinderProj _ (.mk two_pos)) (S.bd v) c₄)
    (h₄' : S.Restricts (collarMap _ (.mk two_pos)) w' c₄) : w = w' := by
  obtain ⟨hvr, hvx, z, hz, hvz⟩ := id hv
  have hxd : S.Restricts Y.bdryIncl x d := restricts_end (s := Y.bdry.cylinderEnd _) (.inr rfl)
    Y.isPL_bdryIncl hvx.restricts ⟨z, hz, hvz.restricts⟩ rfl
  obtain ⟨hvr₂, hvx₂, z₂, hz₂, hvz₂⟩ : S.bd v₂ ∈ S.boundaryConditions (.mk two_pos)
      (p.collarRest (.mk two_pos) (.inl rfl))
      (p.collarCylinder (.mk two_pos) (.inl rfl) ∘ Y.cylinderEnd (.mk two_pos))
      (p.collarCylinder (.mk two_pos) (.inl rfl) ∘ Y.cylinderSide (.mk two_pos)) r x d := by
    obtain ⟨f⟩ := nonempty_hom (.mk zero_lt_one) (.mk two_pos)
    obtain ⟨_, _, -, -, hd⟩ := Y.bdry.exists_isCover_cylinder zero_lt_one one_lt_two
    exact bd_mem_boundaryConditions
      (i' := p.collarCylinder _ (.inl rfl) ∘ Y.cylinderIncl (subset_right zero_lt_one one_lt_two)) f
      hd (p.rightHomeo f) rfl rfl rfl ((p.isPL_collarIncl _).comp (p.isPL_collarRest _ _))
      (((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderIncl _)).comp (Y.isPL_cylinderEnd _))
      ((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderSide _))
      (fun q => p.mem_range_collar_right_incl.2 (.inl ⟨q, rfl⟩))
      (fun q => p.mem_range_collar_right_incl.2 (.inr (.inl ⟨q, rfl⟩))) h₁ h₁' hv
      (LocalRelations.bd_product_mem (x := ⟨x, hxd⟩) hc₁)
  have piece {l m : ℕ} {T : Manifold l} {τ : T → p.collar (.mk two_pos) 0 (.inl rfl)}
      {t : S.Field T} (hτPL : IsPL τ) (hτ : S.RestrictsBd τ (S.bd v₂) t)
      {z : S.Field (T.cylinder .unit)} (hz : S.Restricts (T.cylinderProj .unit) t z)
      {T' : Manifold m} {τ' : T' → p.collar .unit 0 (.inl rfl)} {t' : S.Field T'} (hτ'PL : IsPL τ')
      (hτ'i : Function.Injective τ') (hτ' : S.RestrictsBd τ' (S.bd v) t')
      {g : T.cylinder .unit → T'} (hg : IsPL g → S.Restricts g t' z) :=
    agreeOn_of_collarProj hc₂ h₂' p.isPL_slide h₃ hc₄ h₄' hτPL hτ hz hτ'PL hτ'i hτ' hg
  have foot (q' : withCollar (p.collar (.mk two_pos) 0 (.inl rfl)) .unit) :
      (BoundaryPart.collarProj (p.slide q')).1 =
        Fin.cons ((p.collarHeight (BoundaryPart.collarProj q')).1 - max 0 (min 1
          (((BoundaryPart.whole _).collarHeight q').1 +
            (p.collarHeight (BoundaryPart.collarProj q')).1 - 1)))
          (Fin.tail (n := M.ambientDim) (BoundaryPart.collarProj q').1) := rfl
  have hR := piece (p.isPL_collarRest _ _) hvr₂ hc₃ (p.isPL_collarRest _ _)
    (p.collarRest_injective _ _) hvr (g := p.rest.cylinderProj .unit) (fun _ => hc₃)
    fun q q' h0 h1 => Subtype.ext <| (foot q').trans <| by
      rw [h0, h1]
      have h : (p.rest.cylinderHeight .unit q).1 ≤ 1 := (p.rest.cylinderHeight .unit q).2.2
      have h2 : (0 : ℝ) - max 0 (min 1 ((p.rest.cylinderHeight .unit q).1 + 0 - 1)) = 0 := by
        rw [max_eq_left (min_le_of_right_le (by linarith))]
        exact sub_zero 0
      exact congrArg (fun t : ℝ => (Fin.cons t _ : Fin (M.ambientDim + 1) → ℝ)) h2
  obtain ⟨c₅, hc₅⟩ :=
    S.exists_restricts_product (by omega) (.inl (Y.isProduct_cylinderProj .unit)) x
  have hE := piece ((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderEnd _)) hvx₂ hc₅
    ((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderEnd _))
    ((p.collarCylinder_injective _ _).comp (Y.cylinderEnd_injective _)) hvx
    (g := Y.cylinderProj .unit) (fun _ => hc₅) fun q q' h0 h1 =>
    Subtype.ext <| (foot q').trans <| by
      rw [h0, h1]
      have h : 0 ≤ (Y.cylinderHeight .unit q).1 := (Y.cylinderHeight .unit q).2.1
      have h2 : (2 : ℝ) - max 0 (min 1 ((Y.cylinderHeight .unit q).1 + 2 - 1)) = 1 := by
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        norm_num
      exact congrArg (fun t : ℝ => (Fin.cons t _ : Fin (M.ambientDim + 1) → ℝ)) h2
  have hs (s : unit.carrier) (t : (OneBall.mk two_pos).carrier) :
      t.1 - max 0 (min 1 (s.1 + t.1 - 1)) ∈ unit.carrier := by
    have hs0 : 0 ≤ s.1 := s.2.1
    have hs1 : s.1 ≤ 1 := s.2.2
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : t.1 ≤ 2 := t.2.2
    change 0 ≤ _ ∧ _ ≤ 1
    rcases le_total (s.1 + t.1) 1 with h | h
    · rw [max_eq_left (min_le_of_right_le (by linarith))]
      exact ⟨by linarith, by linarith⟩
    · rcases le_total (s.1 + t.1) 2 with h' | h'
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        exact ⟨by linarith, by linarith⟩
  have hS (hn : n ≠ 0) : S.AgreeOn (n - 1 + 1 + 1) w w' (p.slide ''
      {q | q ∈ range (collarMap _ .unit) ∧ BoundaryPart.collarProj q ∈ range
        (p.collarCylinder (.mk two_pos) (.inl rfl) ∘ Y.cylinderSide (.mk two_pos))}) := by
    obtain ⟨c₆, hc₆⟩ := S.exists_restricts_product (by omega)
      (.inl ((Y.bdry.cylinder (.mk two_pos)).isProduct_cylinderProj .unit)) z₂
    have hd₆ := S.restricts_comp hz₂ hc₆
    refine piece ((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderSide _)) hvz₂ hc₆
      ((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderSide _))
      ((p.collarCylinder_injective _ _).comp (isBoundaryCover_cylinder Y .unit).injective_side) hvz
      (g := fun q => Y.bdry.slice
      ⟨_, hs ((Y.bdry.cylinder _).cylinderHeight .unit q)
        (Y.bdry.cylinderHeight _ ((Y.bdry.cylinder _).cylinderProj .unit q))⟩
      (Y.bdry.cylinderProj _ ((Y.bdry.cylinder _).cylinderProj .unit q)))
      (fun h => S.restricts_of_comp h hz (by exact hd₆)) fun q q' h0 h1 =>
        Subtype.ext <| (foot q').trans ?_
    rw [h0, h1]
    rfl
  have hslide (v : p.collar .unit 0 (.inl rfl)) : p.slide ((externalCollar _ .unit).incl
      (p.collarIncl (subset_left zero_lt_one one_lt_two) v)) =
        (externalCollar _ (.mk two_pos)).incl v := by
    have h : (p.collarHeight v).1 ≤ 1 := (p.collarHeight v).2.2
    have hc : max 0 (min 1 (0 + (p.collarHeight v).1 - 1)) = 0 :=
      max_eq_left (min_le_of_right_le (by linarith))
    refine BoundaryPart.collar_ext ?_ (Subtype.ext ((foot _).trans ?_))
    · exact (congrArg (fun t : ℝ => 0 + t) hc).trans (add_zero 0)
    · exact (congrArg (fun t : ℝ => (Fin.cons ((p.collarHeight v).1 - t) (Fin.tail v.1) :
        Fin (M.ambientDim + 1) → ℝ)) hc).trans (cons_tail_eq (sub_zero _).symm)
  have h0 : S.AgreeOn (n + 1) w w' (range (externalCollar _ (.mk two_pos)).incl) := by
    refine ⟨_, _, v, subset_rfl, ?_, h₄⟩
    exact (funext hslide : _ = (externalCollar _ (.mk two_pos)).incl) ▸
      S.restricts_comp (S.restricts_comp h₃ h₂) h₁
  have h1 : S.AgreeOn (n + 1) w w' (range ((p.slide ∘ (externalCollar _ .unit).incl) ∘
      p.collarCylinder (.mk two_pos) (.inl rfl) ∘
        Y.cylinderIncl (subset_right zero_lt_one one_lt_two))) := by
    refine ⟨_, _, c₁, subset_rfl, S.restricts_comp (S.restricts_comp h₃ h₂) h₁',
      restricts_of_restrictsBd hc₄ h₄' hvx
        ((p.isPL_slide.comp (externalCollar _ .unit).isPL_incl).comp
          ((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderIncl _))) (g := Y.cylinderProj _)
        (fun q => ?_) hc₁⟩
    have h : 1 ≤ (Y.cylinderHeight _ q).1 ∧ (Y.cylinderHeight _ q).1 ≤ 2 :=
      (Y.cylinderHeight _ q).2
    have hc : (Y.cylinderHeight _ q).1 - max 0 (min 1 (0 + (Y.cylinderHeight _ q).1 - 1)) = 1 := by
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    exact Subtype.ext ((foot _).trans
      (congrArg (fun t : ℝ => (Fin.cons t _ : Fin (M.ambientDim + 1) → ℝ)) hc))
  have h2 : S.AgreeOn (n + 1) w w' (range p.slideRest) :=
    ⟨_, _, c₃, subset_rfl, h₃', restricts_of_restrictsBd hc₄ h₄' hvr p.isPL_slideRest
      (g := p.rest.cylinderProj _) (fun q => rfl) hc₃⟩
  have hS' : S.AgreeOn (n + 1) w w' (p.slide '' {q | q ∈ range (collarMap _ .unit) ∧
      BoundaryPart.collarProj q ∈ range (p.collarCylinder (.mk two_pos) (.inl rfl) ∘
        Y.cylinderSide (.mk two_pos))}) := by
    cases n with
    | zero =>
      convert agreeOn_empty w w'
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨q, ⟨-, y, -⟩, -⟩
      exact y.2.2.elim fun _ h => h.1
    | succ n => exact hS n.succ_ne_zero
  refine (((((h0.union h1).union h2).union hR).union hE).union hS').eq fun u => ?_
  simp only [mem_union, or_assoc]
  obtain ⟨R, ρ, hρ, hρi, hρr⟩ :=
    p.rest.exists_side_union .unit (m := ⟨_, left_mem_Icc.2 zero_le_one⟩) (.inl rfl)
  obtain ⟨_, _, -, -, hcover⟩ := p.exists_isCover_slide hρ hρi hρr
  obtain ⟨q, rfl⟩ | hu := hcover.mem_or_mem u
  swap
  · exact .inr (.inr (.inl hu))
  obtain ⟨hq0, hq⟩ | ⟨-, hq⟩ := id q.2
  · obtain ⟨q, rfl⟩ : ∃ q', (externalCollar _ .unit).incl q' = q :=
      ⟨⟨_, hq⟩, Subtype.ext (cons_tail_eq hq0)⟩
    obtain ⟨_, _, -, -, h⟩ := p.exists_isCover_collar_right zero_lt_one one_lt_two
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := h.mem_or_mem q
    exacts [.inl ⟨v, (hslide v).symm⟩, .inr (.inl ⟨v, rfl⟩)]
  · obtain ⟨y, hy, -, hy'⟩ := (BoundaryPart.whole _).exists_collarCylinder_eq hq
    have h : BoundaryPart.collarProj q ∈ range (Manifold.incl _) := ⟨_, Subtype.ext hy'⟩
    refine .inr (.inr (.inr ?_))
    refine (p.mem_range_collar_right_incl.1 h).imp (fun h => ⟨q, ⟨⟨y, hy⟩, h⟩, rfl⟩) (Or.imp
      (fun h => ⟨q, ⟨⟨y, hy⟩, h⟩, rfl⟩) fun h => ⟨q, ⟨⟨y, hy⟩, h⟩, rfl⟩)

end PLBlob.SystemOfFields
