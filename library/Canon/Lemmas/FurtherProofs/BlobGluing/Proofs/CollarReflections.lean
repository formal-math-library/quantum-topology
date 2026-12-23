import Canon.Lemmas.FurtherProofs.BlobGluing.CollarCovers
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.CollarExtension
import Canon.Lemmas.StatementNotions.OneBall.Affine
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Intervals

/-!
# Collars at either end of an interval

Attaching the collar `Y × J` to a part `Y` of the boundary of `M`, with the product field on it, is
a quasi-isomorphism of blob complexes, for every interval `J` and at each of its ends.

## Main results

* `FurtherProofs.BlobGluing.exists_quasiIso_collar_right`
* `FurtherProofs.BlobGluing.exists_quasiIso_collar_left`
-/

open Set PLBlob PLTopology Function CategoryTheory

universe w

namespace PLBlob.OneBall

/-- The unit interval is homeomorphic to every interval, with its ends in either order. -/
theorem exists_homeo_unit (J : OneBall) :
    (∃ f : PLHomeo OneBall.unit.carrier J.carrier, f unit.first = J.first ∧ f unit.last = J.last) ∧
      ∃ f : PLHomeo OneBall.unit.carrier J.carrier, f unit.first = J.last ∧
        f unit.last = J.first := by
  obtain ⟨f⟩ := nonempty_hom .unit J
  let a : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ (J.1.fst + J.1.snd) - AffineMap.id ℝ ℝ
  have ha (t : ℝ) : a t = J.1.fst + J.1.snd - t := rfl
  have hm : MapsTo a J.carrier J.carrier := fun t ht => by
    rw [ha]
    constructor <;> linarith [ht.1, ht.2]
  have hi (t : ℝ) : a (a t) = t := sub_sub_cancel _ t
  let e : PLHomeo J.carrier J.carrier := .ofAffine a a (AffineMap.continuous_of_finiteDimensional _)
    (AffineMap.continuous_of_finiteDimensional _) hm hm (fun t _ => hi t) fun t _ => hi t
  refine ⟨⟨f.1, map_first f, map_last f⟩, f.1.trans e, ?_, ?_⟩
  · exact (congrArg e (map_first f)).trans (Subtype.ext (add_sub_cancel_left _ _))
  · exact (congrArg e (map_last f)).trans (Subtype.ext (add_sub_cancel_right _ _))

end PLBlob.OneBall

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : LocalRelations S K)
  {M : Manifold (n + 1)} {Y : Manifold n} (p : BoundaryPart M Y)

/-- Attaching a collar at either end of an interval. -/
theorem exists_quasiIso_collar {J : OneBall} {m m' : J.carrier}
    (hm : m.1 = J.1.fst ∨ m.1 = J.1.snd) {f : PLHomeo OneBall.unit.carrier J.carrier}
    (h0 : f OneBall.unit.first = m) (h1 : f OneBall.unit.last = m') {b : S.Field M.boundary}
    {r : S.Field p.rest} {x : S.Field Y} {d : S.Field Y.bdry} (hr : S.Restricts p.restIncl b r)
    (hx : S.Restricts p.incl b x) (hd : S.Restricts Y.bdryIncl x d) {b' : S.Field _}
    (hb' : b' ∈ S.boundaryConditions J (p.collarRest J hm) (p.collarCylinder J hm ∘ Y.slice m')
      (p.collarCylinder J hm ∘ Y.cylinderSide J) r x d) :
    ∃ (φ : S.Field M → S.Field (p.collar J m hm)) (h : IsExtension S (p.base J hm) b φ)
      (hb : ∀ y, S.bd y = b → S.bd (φ y) = b'),
        (∀ y, S.bd y = b → ∃ z, S.Restricts (Y.cylinderProj J) x z ∧
          S.Restricts (p.collarCylinder J hm) (φ y) z) ∧ QuasiIso (h.hom U hb) := by
  let F {k : ℕ} (Z : Manifold k) : (Z.cylinder .unit).Homeo (Z.cylinder J) :=
    (heightHomeo Z.ambientDim f).restrict (fun _ hq => hq.1) (fun _ hq => hq.1)
      fun q => and_congr_left' (iff_of_true q.2 (heightHomeo Z.ambientDim f q).2)
  have hf (t : OneBall.unit.carrier) : t.1 = OneBall.unit.1.fst ↔ (f t).1 = m :=
    (Subtype.ext_iff (a2 := OneBall.unit.first)).symm.trans
      ((EquivLike.injective f).eq_iff.symm.trans (h0 ▸ Subtype.ext_iff))
  let e : (p.collar .unit OneBall.unit.1.fst (.inl rfl)).Homeo (p.collar J m hm) :=
    (heightHomeo M.ambientDim f).restrict (fun _ => BoundaryPart.height_mem)
      (fun _ => BoundaryPart.height_mem) fun q => or_congr (and_congr_left' (hf ⟨q.1 0, q.2⟩))
        (and_congr_left' (iff_of_true q.2 (heightHomeo M.ambientDim f q).2))
  have hbase : e ∘ p.base .unit (.inl rfl) = p.base J hm :=
    funext fun _ => Subtype.ext (heightHomeo_cons f h0 _)
  have hrest : e ∘ p.collarRest .unit (.inl rfl) = p.collarRest J hm :=
    funext fun _ => Subtype.ext (heightHomeo_cons f h0 _)
  have hend : F Y ∘ Y.cylinderEnd .unit = Y.slice m' :=
    funext fun _ => Subtype.ext (heightHomeo_cons f h1 _)
  have hsymm {T : Type} (g : T → p.collar .unit OneBall.unit.1.fst (.inl rfl)) :
      e.symm ∘ e ∘ g = g := funext fun _ => e.symm_apply_apply _
  obtain ⟨φ, h, hb, hφ, hq⟩ := exists_quasiIso_collar_unit U p hr hx hd
    (b' := S.map e.boundary.symm b') <| by
      rw [← hrest, ← hend] at hb'
      obtain ⟨hb₁, hb₂, z, hz, hb₃⟩ := hb'
      refine ⟨?_, ?_, S.map (F Y.bdry).symm z, ?_, ?_⟩
      · exact hsymm (p.collarRest .unit _) ▸ hb₁.map e.symm
      · exact hsymm (p.collarCylinder .unit _ ∘ Y.cylinderEnd .unit) ▸ hb₂.map e.symm
      · exact S.restricts_comp hz (S.restricts_map_symm (F Y.bdry).symm z)
      · obtain ⟨g, hg, hgz⟩ := hb₃.map e.symm
        refine ⟨g ∘ F Y.bdry, ?_, S.restricts_comp hgz (S.restricts_map_symm (F Y.bdry).symm z)⟩
        exact (congrArg (· ∘ F Y.bdry) hg).trans
          (hsymm (p.collarCylinder .unit _ ∘ Y.cylinderSide .unit))
  have hb₂ : ∀ y, S.bd y = S.map e.boundary.symm b' → S.bd (S.map e y) = b' := fun y hy => by
    rw [S.bd_map, hy]
    exact S.map_map_symm e.boundary b'
  have h' := isExtension_map (S := S) e (S.map e.boundary.symm b')
  refine ⟨S.map e ∘ φ, hbase ▸ h.comp h' hb, fun y hy => hb₂ _ (hb y hy), fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, hyz⟩ := hφ y hy
    refine ⟨S.map (F Y) z, S.restricts_comp hz (S.restricts_map_symm (F Y) z), ?_⟩
    have h₁ := S.restricts_comp (S.restricts_comp (S.restricts_map e (φ y)) hyz)
      (S.restricts_map_symm (F Y) z)
    exact (funext fun q => congrArg (p.collarCylinder J hm) ((F Y).apply_symm_apply q) :
      (e ∘ p.collarCylinder .unit _) ∘ (F Y).symm = p.collarCylinder J hm) ▸ h₁
  · rw [← hom_comp_hom h h' _ U hb hb₂ _ hbase fun _ _ => rfl]
    have := isIso_hom_map e U (S.map_map_symm e.boundary b') hb₂
    infer_instance

variable (J : OneBall) {b : S.Field M.boundary} {r : S.Field p.rest} {x : S.Field Y}
  {d : S.Field Y.bdry} (hr : S.Restricts p.restIncl b r) (hx : S.Restricts p.incl b x)
  (hd : S.Restricts Y.bdryIncl x d) {b' : S.Field _}
include hr hx hd

/-- **Attaching a collar** to a part of the boundary, with the product field on it. -/
theorem exists_quasiIso_collar_right (hb' : b' ∈ S.boundaryConditions J (p.collarRest J (.inl rfl))
      (p.collarCylinder J (.inl rfl) ∘ Y.cylinderEnd J)
      (p.collarCylinder J (.inl rfl) ∘ Y.cylinderSide J) r x d) :
    ∃ (φ : S.Field M → S.Field (p.collar J J.1.fst (.inl rfl)))
      (h : IsExtension S (p.base J (.inl rfl)) b φ) (hb : ∀ y, S.bd y = b → S.bd (φ y) = b'),
        (∀ y, S.bd y = b → ∃ z, S.Restricts (Y.cylinderProj J) x z ∧
          S.Restricts (p.collarCylinder J (.inl rfl)) (φ y) z) ∧ QuasiIso (h.hom U hb) :=
  have ⟨⟨_, h0, h1⟩, _⟩ := OneBall.exists_homeo_unit J
  exists_quasiIso_collar U p (.inl rfl) h0 h1 hr hx hd hb'

/-- **Attaching a collar** at its last end to a part of the boundary, with the product field. -/
theorem exists_quasiIso_collar_left (hb' : b' ∈ S.boundaryConditions J (p.collarRest J (.inr rfl))
      (p.collarCylinder J (.inr rfl) ∘ Y.cylinderStart J)
      (p.collarCylinder J (.inr rfl) ∘ Y.cylinderSide J) r x d) :
    ∃ (φ : S.Field M → S.Field (p.collar J J.1.snd (.inr rfl)))
      (h : IsExtension S (p.base J (.inr rfl)) b φ) (hb : ∀ y, S.bd y = b → S.bd (φ y) = b'),
        (∀ y, S.bd y = b → ∃ z, S.Restricts (Y.cylinderProj J) x z ∧
          S.Restricts (p.collarCylinder J (.inr rfl)) (φ y) z) ∧ QuasiIso (h.hom U hb) :=
  have ⟨_, _, h0, h1⟩ := OneBall.exists_homeo_unit J
  exists_quasiIso_collar U p (.inr rfl) h0 h1 hr hx hd hb'

end FurtherProofs.BlobGluing
