import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.AttachedFields
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.LensMaps
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.OuterCollar

/-!
# Attaching a collar to the whole boundary

Attaching an external collar to the whole boundary of a manifold, with the product field on it,
induces isomorphisms on the homology of the blob complex.

## Main definitions

* `PLBlob.SystemOfFields.IsCollared S o x w`: the field `x` extended by a product field on an outer
  collar.

## Main results

* `FurtherProofs.BlobGluing.isIso_homologyMap_withCollar`
-/

open Set PLBlob PLTopology Function CategoryTheory HomologicalComplex

universe w

namespace PLBlob.SystemOfFields

variable {n k : ℕ} (S : SystemOfFields n) {V : Manifold (k + 1)}

/-- The field `w` is the field `x` on the embedded manifold and a product field on the outer
collar. -/
def IsCollared (o : CollarEmbedding V V) (x w : S.Field V) : Prop :=
  S.Restricts o.incl w x ∧ ∃ (Z : Manifold (k + 1)) (g : Z → V) (z : S.Field Z),
    IsPL g ∧ (∀ v, v ∈ range o.incl ∨ v ∈ range g) ∧ (∀ q, o.proj (g q) ∈ range V.incl) ∧
      S.Restricts g w z ∧ S.Restricts (o.proj ∘ g) x z

variable {S}

theorem isCollared_refl (x : S.Field V) : S.IsCollared (.refl V) x x := by
  have h : Manifold.IsSum (isEmptyElim : Manifold.empty (k + 1) → V) id :=
    ⟨isPL_of_isEmpty _, isPL_id, injective_of_subsingleton _, injective_id, by
      rw [range_id, range_eq_empty]
      exact isCompl_bot_top⟩
  obtain ⟨z, hz⟩ := S.exists_restricts_summand h x
  exact ⟨S.restricts_id x, _, _, z, h.isPL_left, fun v => .inl ⟨v, rfl⟩, isEmptyElim, hz, hz⟩

/-- Squeezing along a half bicollar adds a collar. -/
theorem IsCollared.trans {o : CollarEmbedding V V} (ho : ∀ b, o.top b = b) {x w w' : S.Field V}
    (h : S.IsCollared o x w) (hb : S.bd w = S.bd x) {H : HalfBicollar V}
    (hH : H.IsSqueezed S w w') : S.IsCollared (o.trans H.collarEmbedding) x w' := by
  obtain ⟨hx, Z, g, z, hgPL, hg, hgb, hz, hgz⟩ := h
  obtain ⟨y, e, hy, he, hp, hc⟩ := hH
  obtain ⟨Z', i, j, hij⟩ := exists_isSum Z H.body
  obtain ⟨f, hi, hj⟩ := exists_comp_eq_comp_eq hij (H.push ∘ g) H.collar
  obtain ⟨z', hz₁, hz₂⟩ := S.exists_sum hij z e
  have hpi : (o.trans H.collarEmbedding).proj ∘ f ∘ i = o.proj ∘ g := by
    rw [hi]
    exact funext fun q => congrArg o.proj (H.collarEmbedding.proj_incl (g q))
  have hpj : (o.trans H.collarEmbedding).proj ∘ f ∘ j = V.incl ∘ H.base ∘ H.proj := by
    rw [hj]
    exact funext fun d => (congrArg o.proj (H.collarEmbedding_proj_collar d)).trans
      ((congrArg (o.proj ∘ V.incl) (ho _).symm).trans (o.proj_top _))
  refine ⟨S.restricts_comp (f := H.push) hp hx, Z', f, z', IsSum.isPL_of_comp hij
    (hi ▸ H.isPL_push.comp hgPL) (hj ▸ H.isPL_collar), fun v => ?_, fun q => ?_, ?_, ?_⟩
  · rcases H.isCover.mem_or_mem v with ⟨v, rfl⟩ | ⟨d, rfl⟩
    · rcases hg v with ⟨v, rfl⟩ | ⟨q, rfl⟩
      · exact .inl ⟨v, rfl⟩
      · exact .inr ⟨i q, congrFun hi q⟩
    · exact .inr ⟨j d, congrFun hj d⟩
  · rcases IsSum.exists_left_or_right hij q with ⟨q, rfl⟩ | ⟨d, rfl⟩
    · exact (hgb q).imp fun _ h => h.trans (congrFun hpi q).symm
    · exact ⟨_, (congrFun hpj d).symm⟩
  · exact S.restricts_sum hij hz₁ hz₂ (hi ▸ S.restricts_comp hp hz) (hj ▸ hc)
  · refine S.restricts_sum hij hz₁ hz₂ (hpi ▸ hgz)
      (hpj ▸ S.restricts_comp (f := V.incl ∘ H.base) ?_ he)
    rw [S.restricts_incl_comp_iff H.isCover.isPL_seam_left] at hy ⊢
    exact hb ▸ hy

/-- A product field on an external collar is pulled back from the boundary. -/
theorem restricts_of_collarProj_eq {J : OneBall} {b : S.Field V.boundary}
    {c : S.Field (V.boundary.cylinder J)} (hc : S.Restricts (V.boundary.cylinderProj J) b c)
    {w : S.Field (withCollar V J)} (hw : S.Restricts (collarMap V J) w c) {l : ℕ} {N : Manifold l}
    {f : N → withCollar V J} (hf : IsPL f) {β : N → V.boundary}
    (hβ : ∀ q, BoundaryPart.collarProj (f q) = V.incl (β q)) {z : S.Field N}
    (hz : S.Restricts β b z) : S.Restricts f w z := by
  let s (q : N) : V.boundary.cylinder J :=
    Manifold.slice _ ((BoundaryPart.whole V).collarHeight (f q)) (β q)
  have hs : collarMap V J ∘ s = f := funext fun q => BoundaryPart.collar_ext rfl (hβ q).symm
  exact hs ▸ S.restricts_comp hw (S.restricts_of_comp (isPL_of_comp_injective
    ((BoundaryPart.whole V).isPL_collarCylinder _ _)
      ((BoundaryPart.whole V).collarCylinder_injective _ _) (hs ▸ hf)) hc hz)

/-- A field with an external product collar, carried to the manifold. -/
theorem IsCollared.map_eq {o : CollarEmbedding V V} {x w : S.Field V} (h : S.IsCollared o x w)
    {J : OneBall} {e : (withCollar V J).Homeo V}
    (he : ∀ v, e ((externalCollar V J).incl v) = o.incl v)
    (he' : ∀ q, o.proj (e q) = BoundaryPart.collarProj q) {u : S.Field (withCollar V J)}
    (hu : S.Restricts (externalCollar V J).incl u x) {c : S.Field (V.boundary.cylinder J)}
    (hc : S.Restricts (V.boundary.cylinderProj J) (S.bd x) c)
    (huc : S.Restricts (collarMap V J) u c) : S.map e u = w := by
  obtain ⟨hx, Z, g, z, hgPL, hg, hgb, hz, hgz⟩ := h
  choose β hβ using hgb
  have hβ' : V.incl ∘ β = o.proj ∘ g := funext hβ
  have h1 : S.Restricts (e.symm ∘ g) u z := restricts_of_collarProj_eq hc huc
    (e.symm.isPL.comp hgPL) (β := β) (fun q => by rw [← he', comp_apply, e.apply_symm_apply, hβ])
    ((S.restricts_incl_comp_iff (isPL_of_comp_injective V.isPL_incl V.incl_injective
      (hβ' ▸ o.isPL_proj.comp hgPL))).1 (hβ' ▸ hgz))
  have h2 : e ∘ (externalCollar V J).incl = o.incl := funext he
  have h3 : e ∘ e.symm ∘ g = g := funext fun q => e.apply_symm_apply (g q)
  exact eq_of_restricts₂ hg (h2 ▸ S.restricts_comp (S.restricts_map e u) hu)
    (h3 ▸ S.restricts_comp (S.restricts_map e u) h1) hx hz

end PLBlob.SystemOfFields

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : LocalRelations S K)
  {V : Manifold (n + 1)} {b : S.Field V.boundary}

/-- Squeezing along several half bicollars, if each of them is the identity on homology. -/
theorem exists_isCollared {l : List (HalfBicollar V)} (hl : ∀ H ∈ l, ∃ (φ : S.Field V → S.Field V)
    (h : ∀ x, S.bd x = b → H.IsSqueezed S x (φ x)) (hb : ∀ x, S.bd x = b → S.bd (φ x) = b),
      ∀ q, homologyMap ((isExtension_of_isSqueezed h).hom U hb) q = 𝟙 _) :
    ∃ (φ : S.Field V → S.Field V) (h : IsExtension S (HalfBicollar.stack l).incl b φ)
      (hb : ∀ x, S.bd x = b → S.bd (φ x) = b),
        (∀ x, S.bd x = b → S.IsCollared (HalfBicollar.stack l) x (φ x)) ∧
          ∀ q, homologyMap (h.hom U hb) q = 𝟙 _ := by
  induction l with
  | nil =>
    have h : IsExtension S (id : V → V) b (S.map (.refl _)) := isExtension_map (.refl _) b
    have hb : ∀ x, S.bd x = b → S.bd (S.map (.refl _) x) = b := fun x hx =>
      (congrArg S.bd (S.map_refl x)).trans hx
    exact ⟨_, h, hb, fun x _ => (S.map_refl x).symm ▸ SystemOfFields.isCollared_refl x, fun q =>
      (congrArg (homologyMap · q) (hom_eq_id h U hb fun x _ => S.map_refl x)).trans
        (homologyMap_id _ q)⟩
  | cons H l ih =>
    obtain ⟨φ, h, hb, hφ, hq⟩ := ih fun H' hH' => hl H' (List.mem_cons_of_mem _ hH')
    obtain ⟨ψ, hψ, hb', hq'⟩ := hl H List.mem_cons_self
    have hbb : ∀ x, S.bd x = b → S.bd (ψ (φ x)) = b := fun x hx => hb' _ (hb x hx)
    have h' := isExtension_of_isSqueezed hψ
    refine ⟨ψ ∘ φ, h.comp h' hb, hbb, fun x hx => (hφ x hx).trans
      (HalfBicollar.stack_top l) ((hb x hx).trans hx.symm) (hψ _ (hb x hx)), fun q => ?_⟩
    refine (congrArg (homologyMap · q) (hom_comp_hom h h' (h.comp h' hb) U hb hb' hbb rfl
      fun x _ => rfl).symm).trans ?_
    rw [homologyMap_comp, hq, hq', Category.comp_id]

variable (V b) in
/-- **Attaching an external collar** to the whole boundary, with the product field on it, and going
back by a homeomorphism that fixes the boundary is the identity on homology. -/
theorem exists_homeo_homologyMap (J : OneBall) : ∃ e : (withCollar V J).Homeo V,
    (∀ β, e (collarMap V J (V.boundary.cylinderEnd J β)) = V.incl β) ∧
      ∀ {φ : S.Field V → S.Field (withCollar V J)}
        (h : IsExtension S (externalCollar V J).incl b φ) {b' : S.Field (withCollar V J).boundary}
        (hb : ∀ x, S.bd x = b → S.bd (φ x) = b') (hb' : ∀ u, S.bd u = b' → S.bd (S.map e u) = b),
          (∀ x, S.bd x = b → ∃ c, S.Restricts (V.boundary.cylinderProj J) b c ∧
            S.Restricts (collarMap V J) (φ x) c) →
              ∀ q, homologyMap (h.hom U hb ≫ (isExtension_map e b').hom U hb') q = 𝟙 _ := by
  choose T hTm hT using fun C : BoundaryChart V => exists_homologyMap_lens U C b
  obtain ⟨l, hl, hfull⟩ := exists_isFull_stack_lens V (fun C => T C ∪ Ici (1 / 2)) fun C => by
    obtain ⟨c, hc, hcT⟩ := (hTm C).exists_mem_Ioo (by norm_num : (0 : ℝ) < 1 / 2)
    exact ⟨c, fun h => h.elim hcT fun h => h.not_gt hc.2, hc.1, by linarith [hc.2]⟩
  obtain ⟨φ₀, h₀, hb₀, hφ₀, hq⟩ := exists_isCollared U (b := b) (l := l) fun H hH => by
    obtain ⟨C, c, hcT, hc, hc1, rfl⟩ := hl H hH
    have : c < 1 / 2 := not_le.1 fun h => hcT (.inr h)
    exact hT C c (fun h => hcT (.inl h)) hc hc1 (by linarith)
  obtain ⟨e, he, he', heb⟩ := exists_homeo_of_isFull J hfull (HalfBicollar.stack_top l)
  refine ⟨e, heb, fun {φ} h b' hb hb' hφ q => ?_⟩
  rw [hom_comp_hom h (isExtension_map e b') h₀ U hb hb' hb₀ (funext he) fun x hx => ?_, hq]
  obtain ⟨c, hc, hxc⟩ := hφ x hx
  exact (hφ₀ x hx).map_eq he he' (h.restricts x hx) (hx ▸ hc) hxc

/-- **Attaching an external collar** to the whole boundary, with the product field on it, is an
isomorphism on homology. -/
theorem isIso_homologyMap_withCollar {J : OneBall} {φ : S.Field V → S.Field (withCollar V J)}
    (h : IsExtension S (externalCollar V J).incl b φ)
    (hφ : ∀ x, S.bd x = b → ∃ c, S.Restricts (V.boundary.cylinderProj J) b c ∧
      S.Restricts (collarMap V J) (φ x) c) {b' : S.Field (withCollar V J).boundary}
    (hb : ∀ x, S.bd x = b → S.bd (φ x) = b')
    (hend : S.RestrictsBd (collarMap V J ∘ V.boundary.cylinderEnd J) b' b) (q : ℕ) :
    IsIso (homologyMap (h.hom U hb) q) := by
  obtain ⟨e, he, H⟩ := exists_homeo_homologyMap U V b J
  have hbb : S.map e.boundary b' = b := by
    obtain ⟨g, hg, hgb⟩ := hend
    have h1 : e.boundary ∘ g = id := funext fun β =>
      V.incl_injective ((congrArg e (congrFun hg β)).trans (he β))
    exact S.restricts_unique (S.restricts_id _)
      (h1 ▸ S.restricts_comp (S.restricts_map e.boundary b') hgb)
  have hb' : ∀ u, S.bd u = b' → S.bd (S.map e u) = b := fun u hu => by rw [S.bd_map, hu, hbb]
  have h1 := H h hb hb' hφ q
  have := isIso_hom_map e U hbb hb'
  rw [homologyMap_comp] at h1
  have : IsIso (homologyMap (h.hom U hb) q ≫
    homologyMap ((isExtension_map e b').hom U hb') q) := h1 ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (homologyMap ((isExtension_map e b').hom U hb') q)

end FurtherProofs.BlobGluing
