import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.TrivialisedGluing

/-!
# Torsors trivialised on both pieces

Let torsors on `Y` be glued from `U` and `D` along `D'`.  Then the torsors with a trivialisation on
`U` and one on `D` are the points of the group on `D'`: the two trivialisations differ by such a
point, and each point comes from exactly one torsor up to a unique isomorphism.

## Main results

* `FurtherNotions.TorsorGluing.existsUnique_translate`
* `FurtherNotions.TorsorGluing.Glues.exists_sections`
* `FurtherNotions.TorsorGluing.Glues.existsUnique_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace FurtherNotions.TorsorGluing

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y U D D' : Over B} {v : D' ⟶ U} {l : D' ⟶ D}
  {j : U ⟶ Y} {i : D ⟶ Y}

/-- A map of torsors carries translates to translates. -/
@[reassoc]
theorem lift_act_hom {Q : SchemeTorsor G U} {P : SchemeTorsor G Y} (m : MapOver j Q P) {T : Over B}
    (x : T ⟶ Q.tot) (g : T ⟶ G) :
    lift x g ≫ Q.act ≫ m.hom = lift (x ≫ m.hom) g ≫ P.act := by
  rw [m.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd]

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

variable (l) in
/-- The map of trivial torsors over a map of their bases that multiplies by the inverse of `g`. -/
def divMap (g : D' ⟶ G) : MapOver l (SchemeTorsor.trivial G D') (SchemeTorsor.trivial G D) :=
  sectionMap (G := G) (j := l)
    { torsor := SchemeTorsor.trivial G D
      triv := lift (l ≫ unitSection G D) g⁻¹ ≫ (SchemeTorsor.trivial G D).act
      triv_proj := by
        rw [Category.assoc, (SchemeTorsor.trivial G D).act_proj, lift_fst_assoc, Category.assoc,
          unitSection_proj, Category.comp_id] }

@[reassoc]
theorem unitSection_divMap (g : D' ⟶ G) : unitSection G D' ≫ (divMap l g).hom =
    lift (l ≫ unitSection G D) g⁻¹ ≫ (SchemeTorsor.trivial G D).act :=
  unitSection_sectionMap _

/-- Two maps out of trivial torsors agree, up to `g`, exactly when their values on the unit sections
differ by `g`. -/
theorem trivialMap_comp_eq_iff {P : SchemeTorsor G Y} {g : D' ⟶ G}
    (p : MapOver j (SchemeTorsor.trivial G U) P) (q : MapOver i (SchemeTorsor.trivial G D) P) :
    (trivialMap G v).hom ≫ p.hom = (divMap l g).hom ≫ q.hom ↔
      lift (v ≫ unitSection G U ≫ p.hom) g ≫ P.act = l ≫ unitSection G D ≫ q.hom := by
  have hq : unitSection G D' ≫ (divMap l g).hom ≫ q.hom =
      lift (l ≫ unitSection G D ≫ q.hom) g⁻¹ ≫ P.act := by
    rw [unitSection_divMap_assoc, lift_act_hom, Category.assoc]
  refine ⟨fun h => ?_, fun h => trivial_hom_ext (m := (trivialMap G v).comp p)
    (m' := (divMap l g).comp q) ?_⟩
  · have h := unitSection G D' ≫= h
    rw [unitSection_trivialMap_assoc, hq] at h
    rw [h, ← P.action.act_mul, inv_mul_cancel, P.action.act_one_point]
  · refine (unitSection_trivialMap_assoc _ _).trans (Eq.trans ?_ hq.symm)
    rw [← h, ← P.action.act_mul, mul_inv_cancel, P.action.act_one_point]

/-- **A point `g` of the group on the common part glues the trivial torsors**: there is a torsor
with a trivialisation on each of the pieces, of which the second is `g` times the first. -/
theorem Glues.exists_sections (h : Glues G v l j i) (g : D' ⟶ G) :
    ∃ (a : TrivialisedTorsor G j) (s : D ⟶ a.torsor.tot), s ≫ a.torsor.proj = i ∧
      lift (v ≫ a.triv) g ≫ a.torsor.act = l ≫ s := by
  obtain ⟨N, p, q, hpq⟩ := h.exists_torsor (trivialMap G v) (divMap l g)
  refine ⟨⟨N, unitSection G U ≫ p.hom, ?_⟩, unitSection G D ≫ q.hom, ?_,
    (trivialMap_comp_eq_iff p q).1 hpq⟩
  · rw [Category.assoc, p.isPullback.w, unitSection_proj_assoc]
  · rw [Category.assoc, q.isPullback.w, unitSection_proj_assoc]

/-- The gluing of trivial torsors by `g` is unique up to a unique isomorphism. -/
theorem Glues.existsUnique_iso (h : Glues G v l j i) {g : D' ⟶ G} {a a' : TrivialisedTorsor G j}
    {s : D ⟶ a.torsor.tot} {s' : D ⟶ a'.torsor.tot} (hs : s ≫ a.torsor.proj = i)
    (hs' : s' ≫ a'.torsor.proj = i) (hg : lift (v ≫ a.triv) g ≫ a.torsor.act = l ≫ s)
    (hg' : lift (v ≫ a'.triv) g ≫ a'.torsor.act = l ≫ s') :
    ∃! e : a.torsor ≅ a'.torsor, a.triv ≫ e.hom.hom = a'.triv ∧ s ≫ e.hom.hom = s' := by
  let p (b : TrivialisedTorsor G j) (r : D ⟶ b.torsor.tot) (hr : r ≫ b.torsor.proj = i) :
      MapOver i (SchemeTorsor.trivial G D) b.torsor := sectionMap (G := G) ⟨b.torsor, r, hr⟩
  have hp (b : TrivialisedTorsor G j) (r : D ⟶ b.torsor.tot) (hr : r ≫ b.torsor.proj = i) :
      unitSection G D ≫ (p b r hr).hom = r := unitSection_sectionMap _
  obtain ⟨m, ⟨hm₁, hm₂⟩, hm'⟩ := h.existsUnique_hom (trivialMap G v) (divMap l g) (sectionMap a)
    (p a s hs) ((trivialMap_comp_eq_iff _ _).2 (by rwa [unitSection_sectionMap, hp]))
    (sectionMap a') (p a' s' hs')
    ((trivialMap_comp_eq_iff _ _).2 (by rwa [unitSection_sectionMap, hp]))
  refine ⟨asIso m, ⟨?_, ?_⟩, fun e he => Iso.ext (hm' e.hom ⟨?_, ?_⟩)⟩
  · rw [asIso_hom, ← unitSection_sectionMap a, ← unitSection_sectionMap a', Category.assoc, hm₁]
  · rw [asIso_hom, ← hp a s hs, Category.assoc, hm₂, hp]
  · refine trivial_hom_ext (m := (sectionMap a).comp (.ofIso e)) (m' := sectionMap a') ?_
    exact (unitSection_sectionMap_assoc _ _).trans (he.1.trans (unitSection_sectionMap _).symm)
  · refine trivial_hom_ext (m := (p a s hs).comp (.ofIso e)) (m' := p a' s' hs') ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.hom.hom) (hp a s hs))).trans
      (he.2.trans (hp a' s' hs').symm)

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Two trivialisations of a torsor differ by one point of the group on the common part. -/
theorem existsUnique_translate {P : SchemeTorsor G Y} {r : U ⟶ P.tot} {s : D ⟶ P.tot}
    (hr : r ≫ P.proj = j) (hs : s ≫ P.proj = i) (w : v ≫ j = l ≫ i) :
    ∃! g : D' ⟶ G, lift (v ≫ r) g ≫ P.act = l ≫ s := by
  have e : (l ≫ s) ≫ P.proj = (v ≫ r) ≫ P.proj := by rw [Category.assoc, Category.assoc, hr, hs, w]
  have h := P.isPullback.lift_fst _ _ e
  rw [← CartesianMonoidalCategory.lift_comp_fst_snd (P.isPullback.lift (l ≫ s) (v ≫ r) e),
    P.isPullback.lift_snd] at h
  refine ⟨_, h, fun g hg => ?_⟩
  have hz : lift (v ≫ r) g = lift (v ≫ r) (P.isPullback.lift (l ≫ s) (v ≫ r) e ≫ snd _ _) :=
    P.isPullback.hom_ext (hg.trans h.symm) (by simp)
  simpa using hz =≫ snd _ _

/-- Restricted to `D`, a torsor trivialised on both pieces is the trivial one, with the inverse of
the point by which its trivialisations differ. -/
theorem toClass_pullback_eq {a : TrivialisedTorsor G j} {s : D ⟶ a.torsor.tot} {g : D' ⟶ G}
    (hs : s ≫ a.torsor.proj = i) (hg : lift (v ≫ a.triv) g ≫ a.torsor.act = l ≫ s)
    (w : v ≫ j = l ≫ i) :
    a.toClass.pullback i v w = (TrivialisedTorsor.ofSection l g⁻¹).toClass := by
  let b : TrivialisedTorsor G i := ⟨a.torsor, s, hs⟩
  refine (TrivialisedTorsor.toClass_eq_pullback (b := TrivialisedTorsor.ofSection l g⁻¹) w
    (sectionMap b).hom (sectionMap b).isPullback (sectionMap b).act_hom ?_).symm
  have h : lift l g⁻¹ ≫ lift (fst D G ≫ s) (snd D G) ≫ a.torsor.act =
      lift (l ≫ s) g⁻¹ ≫ a.torsor.act := by rw [comp_lift_assoc, lift_fst_assoc, lift_snd]
  refine h.trans ?_
  rw [← hg, ← a.torsor.action.act_mul, mul_inv_cancel, a.torsor.action.act_one_point]

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The two trivialisations of an inverse image differ by the inverse image of the point by which
those of the torsor differ. -/
theorem exists_section_pullback {Y₁ U₁ D₁ D₁' : Over B} {v₁ : D₁' ⟶ U₁} {l₁ : D₁' ⟶ D₁}
    {j₁ : U₁ ⟶ Y₁} {i₁ : D₁ ⟶ Y₁} {f : Y₁ ⟶ Y} {fU : U₁ ⟶ U} {fD : D₁ ⟶ D} {fD' : D₁' ⟶ D'}
    (wj : fU ≫ j = j₁ ≫ f) (wi : fD ≫ i = i₁ ≫ f) (wv : fD' ≫ v = v₁ ≫ fU)
    (wl : fD' ≫ l = l₁ ≫ fD) (w : v₁ ≫ j₁ = l₁ ≫ i₁) {a : TrivialisedTorsor G j}
    {s : D ⟶ a.torsor.tot} {g : D' ⟶ G} (hs : s ≫ a.torsor.proj = i)
    (hg : lift (v ≫ a.triv) g ≫ a.torsor.act = l ≫ s) :
    ∃ s₁ : D₁ ⟶ (a.pullback f fU wj).torsor.tot, s₁ ≫ (a.pullback f fU wj).torsor.proj = i₁ ∧
      s₁ ≫ a.torsor.pullbackFst f = fD ≫ s ∧
      lift (v₁ ≫ (a.pullback f fU wj).triv) (fD' ≫ g) ≫ (a.pullback f fU wj).torsor.act =
        l₁ ≫ s₁ := by
  have h := a.torsor.isPullback_pullbackFst f
  have ht : (a.pullback f fU wj).triv ≫ a.torsor.pullbackFst f = fU ≫ a.triv :=
    a.pullback_triv_fst f fU wj
  refine ⟨h.lift (fD ≫ s) i₁ (by rw [Category.assoc, hs, wi]), h.lift_snd _ _ _, h.lift_fst _ _ _,
    h.hom_ext ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, h.lift_fst]
    refine (lift_act_hom (.ofPullback a.torsor f) _ _).trans ?_
    change lift ((v₁ ≫ (a.pullback f fU wj).triv) ≫ a.torsor.pullbackFst f) _ ≫ _ = _
    rw [Category.assoc, ht, ← reassoc_of% wv, ← comp_lift_assoc, hg, reassoc_of% wl]
  · rw [Category.assoc, Category.assoc, h.lift_snd, (a.torsor.pullback f).act_proj, lift_fst_assoc,
      Category.assoc, (a.pullback f fU wj).triv_proj, w]

end FurtherNotions.TorsorGluing
