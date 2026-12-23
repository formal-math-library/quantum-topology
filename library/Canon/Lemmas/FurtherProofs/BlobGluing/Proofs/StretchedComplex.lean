/-
The blob complex of a union with a cylinder between the two manifolds.
-/
import Canon.Lemmas.Homology.HomotopyOverField
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.CollarReflections
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.StretchedHomeo
import Canon.Lemmas.FurtherProofs.BlobGluing.StretchedConditions
import Canon.Lemmas.StatementNotions.PLBlobMaps.Functoriality

/-!
# The blob complex of `M ∪ Y × [0, 1] ∪ M'`

Let `W` be glued from `M` and `M'` along `Y`.  Over a field, the blob complex of
`M ∪ Y × [0, 1] ∪ M'` is homotopy equivalent to that of `W`.

## Main results

* `FurtherProofs.BlobGluing.nonempty_homotopyEquiv_stretch`
-/

open CategoryTheory Function PLBlob PLTopology Set

universe w

noncomputable section

namespace PLBlob

variable {n k : ℕ}

/-- A homeomorphism gives an isomorphism of blob complexes. -/
def LocalRelations.pushIso {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K]
    (U : LocalRelations S K) {X W : Manifold (n + 1)} (e : X.Homeo W) (b : S.Field X.boundary) :
    U.blobComplex {b} ≅ U.blobComplex {S.map e.boundary b} := by
  have h : ∀ x, S.bd x ∈ ({b} : Set _) →
      ∃ w, S.Splits (.homeo e) w x ∧ S.bd w ∈ ({S.map e.boundary b} : Set _) := fun x hx =>
    ⟨S.map e x, S.restricts_map e x, by rw [S.bd_map, mem_singleton_iff.1 hx]; rfl⟩
  have h' : ∀ w, S.bd w ∈ ({S.map e.boundary b} : Set _) →
      ∃ x, S.Splits (.homeo e.symm) x w ∧ S.bd x ∈ ({b} : Set _) := fun w hw =>
    ⟨S.map e.symm w, S.restricts_map e.symm w, by
      rw [S.bd_map, mem_singleton_iff.1 hw]
      exact S.restricts_homeo_iff.1 (S.restricts_map_symm e.boundary b)⟩
  exact {
    hom := U.push (.homeo e) h
    inv := U.push (.homeo e.symm) h'
    hom_inv_id := (LocalRelations.push_comp_push (h := .homeo e) (h' := .homeo e.symm)
      (h'' := .homeo (.refl _)) (funext fun x => (e.symm_apply_apply x).symm) _ _ fun x hx =>
        ⟨x, S.restricts_id x, hx⟩).trans (LocalRelations.push_eq_id rfl _)
    inv_hom_id := (LocalRelations.push_comp_push (h := .homeo e.symm) (h' := .homeo e)
      (h'' := .homeo (.refl _)) (funext fun x => (e.apply_symm_apply x).symm) _ _ fun x hx =>
        ⟨x, S.restricts_id x, hx⟩).trans (LocalRelations.push_eq_id rfl _) }

/-- A homeomorphism of cylinders that turns the heights around. -/
theorem Manifold.exists_homeo_cylinder {X Y : Manifold k} (κ : X.Homeo Y) :
    ∃ f : (X.cylinder .unit).Homeo (Y.cylinder .unit), ∀ q, f q =
      Y.slice (unitInterval.symm (X.cylinderHeight .unit q)) (κ (X.cylinderProj .unit q)) := by
  have hσ : IsPL (unitInterval.symm : OneBall.unit.carrier → OneBall.unit.carrier) :=
    isPL_of_affine unitInterval.continuous_symm (AffineMap.lineMap (1 : ℝ) 0) fun t => by
      simp [AffineMap.lineMap_apply, sub_eq_neg_add]
  let f (q : X.cylinder .unit) : Y.cylinder .unit :=
    Y.slice (unitInterval.symm (X.cylinderHeight .unit q)) (κ (X.cylinderProj .unit q))
  have hf : IsPL f := isPL_cons (hσ.comp (X.isPL_cylinderHeight .unit))
    (κ.isPL.comp (X.isPL_cylinderProj .unit)) fun _ => rfl
  have hb : Bijective f := by
    refine ⟨fun q r h => Manifold.cylinder_ext
      (unitInterval.symm_inj.1 (congrArg (Y.cylinderHeight .unit) h))
      (EquivLike.injective κ (congrArg (Y.cylinderProj .unit) h)), fun q => ?_⟩
    exact ⟨X.slice (unitInterval.symm (Y.cylinderHeight .unit q)) (κ.symm (Y.cylinderProj .unit q)),
      Manifold.cylinder_ext (unitInterval.symm_symm _) (κ.apply_symm_apply _)⟩
  obtain ⟨e, he⟩ := exists_homeo_of_bijective hf hb
  exact ⟨e, congrFun he⟩

/-- A part of the boundary of a manifold has the same boundary as the rest. -/
theorem BoundaryPart.exists_homeo_bdry {M : Manifold (k + 1)} {Y : Manifold k}
    (p : BoundaryPart M Y) : ∃ κ : Y.bdry.Homeo p.rest.bdry,
      ∀ y, p.restIncl (p.rest.bdryIncl (κ y)) = p.incl (Y.bdryIncl y) := by
  obtain ⟨ι, hι, hιr, hιp⟩ := p.exists_corner
  have h (y) := (hιp (ι y) _).2 ⟨y, rfl, rfl⟩
  let f (y : Y.bdry) : p.rest.bdry := ⟨(ι y).1, ι y, hιr y, rfl⟩
  have hf : Bijective f := by
    refine ⟨fun x y hxy => Y.bdryIncl_injective (p.incl_injective ((h x).symm.trans (.trans
      (congrArg (p.restIncl ∘ p.rest.bdryIncl) hxy) (h y)))), fun z => ?_⟩
    obtain ⟨y, hy⟩ := p.restIncl_mem_range_iff.2 ⟨z, rfl⟩
    obtain ⟨x, hx, -⟩ := (hιp _ _).1 hy.symm
    exact ⟨x, p.rest.bdryIncl_injective hx.symm⟩
  obtain ⟨κ, hκ⟩ := exists_homeo_of_bijective ((isPL_iff_val fun _ => rfl).1 hι) hf
  exact ⟨κ, fun y => hκ ▸ h y⟩

end PLBlob

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : LocalRelations S K)
  {M M' W : Manifold (n + 1)} {Y : Manifold n}

/-- The blob complex of `M ∪ Y × [0, 1] ∪ M'` is homotopy equivalent to that of the union of `M` and
`M'`. -/
theorem nonempty_homotopyEquiv_stretch (G : GluedAlong M M' Y W) (c : S.SplitBoundaryValue G) :
    Nonempty (HomotopyEquiv (U.blobComplex {c.value})
      (U.blobComplex (G.stretchConditions c.left c.right c.corner))) := by
  obtain ⟨κ, hκ⟩ := G.left.exists_homeo_bdry
  have hl : S.Restricts G.restPart.incl c.value c.left := by
    obtain ⟨g, hg, h⟩ := c.restricts_left
    exact W.incl_injective.comp_left (hg.trans (funext G.incl_restPart).symm) ▸ h
  obtain ⟨ρ, hρ⟩ := G.exists_homeo_restPart
  have hr : S.Restricts G.restPart.restIncl c.value (S.map ρ c.right) := by
    obtain ⟨g, hg, h⟩ := c.restricts_right
    have hgρ : g ∘ ρ.symm = G.restPart.restIncl := W.incl_injective.comp_left <| funext fun x =>
      (congrFun hg _).trans ((hρ _).symm.trans
        (congrArg (W.incl ∘ G.restPart.restIncl) (ρ.apply_symm_apply x)))
    exact hgρ ▸ S.restricts_comp h (S.restricts_map_symm ρ c.right)
  have hd : S.Restricts G.left.rest.bdryIncl c.left (S.map κ c.corner) := by
    obtain ⟨g, hg, h⟩ := c.restricts_corner
    have hgκ : G.restPart.incl ∘ G.left.rest.bdryIncl ∘ κ = g :=
      W.incl_injective.comp_left ((funext fun y => (G.incl_restPart _).trans
        (congrArg (G.inl ∘ M.incl) (hκ y))).trans hg.symm)
    have := S.restricts_comp (S.restricts_of_comp (G.left.rest.isPL_bdryIncl.comp κ.isPL) hl
      (hgκ ▸ h)) (S.restricts_map_symm κ c.corner)
    exact (funext fun z => congrArg _ (κ.apply_symm_apply z) :
      (G.left.rest.bdryIncl ∘ κ) ∘ κ.symm = G.left.rest.bdryIncl) ▸ this
  obtain ⟨ι, hιPL, -, hι⟩ := G.restPart.exists_corner
  have hι' (y) := (hι (ι y) _).2 ⟨y, rfl, rfl⟩
  obtain ⟨b, hb, -⟩ := SystemOfFields.existsUnique_collar_right (J := .unit) G.restPart hι'
    (S.restricts_of_comp hιPL hr ((funext hι' : G.restPart.restIncl ∘ ι = _) ▸
      S.restricts_comp hl hd)) hd (by omega)
  obtain ⟨φ, h, hφ, -, hq⟩ := exists_quasiIso_collar_right U G.restPart .unit hr hl hd hb
  obtain ⟨E, -⟩ := HomologicalComplex.nonempty_homotopyEquiv_of_quasiIso (h.hom U hφ)
  obtain ⟨e, hel, her, hes⟩ := G.exists_homeo_stretch
  have heb : S.map e.boundary b ∈ G.stretchConditions c.left c.right c.corner := by
    obtain ⟨hb₁, hb₂, z, hz, hbz⟩ := hb
    obtain ⟨f, hf⟩ := Manifold.exists_homeo_cylinder κ
    obtain ⟨g, hg, hgc⟩ := hb₁.map e
    refine ⟨(funext hel : _ = G.leftRest) ▸ hb₂.map e, ⟨g ∘ ρ, funext fun x => ?_,
      S.restricts_comp hgc (S.restricts_map ρ c.right)⟩, S.map f.symm z, ?_, ?_⟩
    · exact (congrFun hg (ρ x)).trans ((congrArg (fun w => e (G.restPart.base .unit (.inl rfl) w))
        (hρ x)).trans (her x))
    · exact S.restricts_of_comp (Y.bdry.isPL_cylinderProj _) (S.restricts_map κ c.corner)
        ((funext fun q => congrArg _ (hf q) : G.left.rest.bdry.cylinderProj .unit ∘ f =
          κ ∘ Y.bdry.cylinderProj .unit) ▸ S.restricts_comp hz (S.restricts_map_symm f.symm z))
    · obtain ⟨g, hg, hgz⟩ := hbz.map e
      refine ⟨g ∘ f, funext fun q => (congrFun hg (f q)).trans ?_,
        S.restricts_comp hgz (S.restricts_map_symm f.symm z)⟩
      exact (congrArg (fun q => e (G.restPart.collarCylinder .unit _
        (G.left.rest.cylinderSide .unit q))) (hf q)).trans
          (hes (G.left.rest.bdryIncl ∘ κ) hκ
            (unitInterval.symm (Y.bdry.cylinderHeight .unit q)) (Y.bdry.cylinderHeight .unit q)
            (sub_add_cancel (1 : ℝ) _) (Y.bdry.cylinderProj .unit q))
  rw [(G.subsingleton_stretchConditions _ _ _).eq_singleton_of_mem heb]
  exact ⟨E.trans (.ofIso (U.pushIso e b))⟩

end FurtherProofs.BlobGluing

end
