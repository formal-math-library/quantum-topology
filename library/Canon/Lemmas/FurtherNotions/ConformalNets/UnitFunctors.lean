/-
Functors of identity sectors along one collapse are naturally isomorphic.
-/
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FurtherNotions.ConformalNets.PointIdentity
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Halves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vacuum
import Canon.FieldTheoryResults.ConformalNets.Functors

/-!
# Functors of identity sectors

Two functors of identity sectors along one collapse read the sectors of vacuum sectors through two
identifications. These differ by unitaries that commute with the images of both fused defects above
and with the lower half, so by automorphisms of the identity sectors. These form a natural
isomorphism of the two functors.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open FieldTheoryResults.ConformalNets
open BiInterval (standard isUpper_standard isLower_standard_reverse)

/-- Morphisms of sectors with the same values on the two defects and one operator are equal. -/
theorem hom_ext_of_map {X Y : SectorObj} {k k' : X ⟶ Y}
    (hu : SectorObj.upperFunctor.map k = SectorObj.upperFunctor.map k')
    (hl : SectorObj.lowerFunctor.map k = SectorObj.lowerFunctor.map k')
    (h : k.toCLM = k'.toCLM) : k = k' :=
  SectorHom.ext (congrArg DefectHom.src hu :) (congrArg DefectHom.tgt hu :)
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hu :))
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hl :)) h

/-- Two functors whose values are `P` on objects, and on morphisms agree up to automorphisms of
these values, are isomorphic. -/
theorem exists_natIso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} {P : C → D}
    (hF : ∀ X, F.obj X = P X) (hG : ∀ X, G.obj X = P X) (e : ∀ X, P X ≅ P X)
    (h : ∀ {X Y} (f : X ⟶ Y), ∃ k k' : P X ⟶ P Y, F.map f ≫ eqToHom (hF Y) = eqToHom (hF X) ≫ k ∧
      G.map f ≫ eqToHom (hG Y) = eqToHom (hG X) ≫ k' ∧ k ≫ (e Y).hom = (e X).hom ≫ k') :
    ∃ τ : F ≅ G, ∀ X, τ.hom.app X = eqToHom (hF X) ≫ (e X).hom ≫ eqToHom (hG X).symm := by
  refine ⟨NatIso.ofComponents (fun X => eqToIso (hF X) ≪≫ e X ≪≫ eqToIso (hG X).symm)
    fun {X Y} f => ?_, fun X => by simp⟩
  obtain ⟨k, k', hk, hk', hkk⟩ := h f
  have h₁ : k' ≫ eqToHom (hG Y).symm = eqToHom (hG X).symm ≫ G.map f := by
    rw [← cancel_epi (eqToHom (hG X)), ← Category.assoc, ← hk']
    simp
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [← Category.assoc, hk, Category.assoc, ← Category.assoc k, hkk, Category.assoc, h₁]

/-- An endomorphism that a functor sends to the identity, seen between equal objects. -/
theorem exists_map_eq_eqToHom {C D : Type*} [Category C] [Category D] {U : C ⥤ D} {a b c : C}
    (h : a = b) (h' : b = c) {e : b ⟶ b} (he : U.map e = 𝟙 (U.obj b)) :
    ∃ w, U.map (eqToHom h ≫ e ≫ eqToHom h') = eqToHom w := by
  subst h h'
  exact ⟨rfl, by simpa using he⟩

/-- A unitary of a sector that commutes with the images of two fused defects above and with the
half below is an automorphism of the sector over the identities. -/
theorem exists_sectorIso_of_fusion {A B C : FiniteNet} {D : Defect A B} {E : Defect B C}
    {F G : Defect A C} (φ : BicolouredNet.Fusion D.net E.net F.net) {H : DefectSector F G}
    (W : H.sector.space ≃ₗᵢ[ℂ] H.sector.space)
    (hl : ∀ x v, W (H.sector.upper _ isUpper_standard (φ.left _ x) v) =
      H.sector.upper _ isUpper_standard (φ.left _ x) (W v))
    (hr : ∀ y v, W (H.sector.upper _ isUpper_standard (φ.right _ y) v) =
      H.sector.upper _ isUpper_standard (φ.right _ y) (W v))
    (h : ∀ x v, W (H.sector.lower _ isLower_standard_reverse x v) =
      H.sector.lower _ isLower_standard_reverse x (W v)) :
    ∃ e : (⟨A, C, F, G, H⟩ : SectorObj) ≅ ⟨A, C, F, G, H⟩,
      SectorObj.upperFunctor.map e.hom = 𝟙 _ ∧ SectorObj.lowerFunctor.map e.hom = 𝟙 _ ∧
        ∀ v, SectorHom.toCLM e.hom v = W v :=
  exists_sectorIso_of_halves (DefectIsoOver.id F.net) (DefectIsoOver.id G.net) W
    (fun z v => DFunLike.congr_fun (Sector.comp_eq_of_generated
      (f₁ := (φ.left standard).toStarAlgHom.toAlgHom.toLinearMap)
      (f₂ := (φ.right standard).toStarAlgHom.toAlgHom.toLinearMap)
      (H.sector.upper_normal _ _) (H.sector.upper_normal _ _) (map_star (φ.left _).toStarAlgHom)
      (map_star (φ.right _).toStarAlgHom) (φ.generate standard)
      (W.toContinuousLinearEquiv : H.sector.space →L[ℂ] H.sector.space)
      (fun x => ContinuousLinearMap.ext (hl x)) (fun y => ContinuousLinearMap.ext (hr y)) z) v) h

/-- Two identifications that carry one operator to one operator differ by a unitary that commutes
with it. -/
theorem symm_trans_comm {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {u u' : V ≃ₗᵢ[ℂ] W} {T : V →L[ℂ] V}
    {S : W →L[ℂ] W} (h : ∀ v, u (T v) = S (u v)) (h' : ∀ v, u' (T v) = S (u' v)) (w : W) :
    (u.symm.trans u') (S w) = S ((u.symm.trans u') w) := by
  obtain ⟨v, rfl⟩ := u.surjective w
  simp only [← h, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply, h']

/-- A functor from defects to sectors that sends a defect `X` to the sector `S X`, and a morphism
`f` to the map of vacuum sectors over `f` read through identifications `u`, above over the only
isomorphism with the property `Q f`. -/
def IsRead (O : Operations) {P : ∀ X : DefectObj, Defect X.src X.tgt}
    (S : ∀ X, DefectSector (P X) X.defect)
    (Q : ∀ {X Y : DefectObj} (f : X ⟶ Y), DefectIsoOver f.src f.tgt (P X).net (P Y).net → Prop)
    (u : ∀ X : DefectObj, (O.vacuum X.defect).sector.space ≃ₗᵢ[ℂ] (S X).sector.space)
    (F : DefectObj ⥤ SectorObj) : Prop :=
  ∀ {X Y : DefectObj} (f : X ⟶ Y),
    ∃ (k : (⟨X.src, X.tgt, P X, X.defect, S X⟩ : SectorObj) ⟶ ⟨Y.src, Y.tgt, P Y, Y.defect, S Y⟩)
      (κ : DefectIsoOver f.src f.tgt (P X).net (P Y).net)
      (g : (O.vacuum X.defect).sector.space →L[ℂ] (O.vacuum Y.defect).sector.space)
      (hX : F.obj X = ⟨X.src, X.tgt, P X, X.defect, S X⟩)
      (hY : F.obj Y = ⟨Y.src, Y.tgt, P Y, Y.defect, S Y⟩),
      F.map f ≫ eqToHom hY = eqToHom hX ≫ k ∧
        SectorObj.upperFunctor.map k = ⟨f.src, f.tgt, κ⟩ ∧ SectorObj.lowerFunctor.map k = f ∧
        Q f κ ∧ IsVacuumMap (X := (O.vacuum X.defect).sector.toBimodule)
          (X' := (O.vacuum Y.defect).sector.toBimodule) (f.iso.hom standard)
          (O.vacuumIso X.defect) (O.vacuumIso Y.defect) g ∧
        ∀ v, k.toCLM (u X v) = u Y (g v)

variable {O : Operations} {P : ∀ X : DefectObj, Defect X.src X.tgt}
  {S : ∀ X, DefectSector (P X) X.defect}
  {Q : ∀ {X Y : DefectObj} (f : X ⟶ Y), DefectIsoOver f.src f.tgt (P X).net (P Y).net → Prop}
  {u u' : ∀ X : DefectObj, (O.vacuum X.defect).sector.space ≃ₗᵢ[ℂ] (S X).sector.space}
  {F G : DefectObj ⥤ SectorObj}

/-- Two such functors with identifications that differ by automorphisms of the sectors are
naturally isomorphic over the identities of the defects. -/
theorem IsRead.exists_iso (hQ : ∀ {X Y : DefectObj} (f : X ⟶ Y) {κ κ'}, Q f κ → Q f κ' → κ = κ')
    (hF : IsRead O S Q u F) (hG : IsRead O S Q u' G)
    (he : ∀ X : DefectObj, ∃ e : (⟨X.src, X.tgt, P X, X.defect, S X⟩ : SectorObj) ≅
      ⟨X.src, X.tgt, P X, X.defect, S X⟩, SectorObj.upperFunctor.map e.hom = 𝟙 _ ∧
        SectorObj.lowerFunctor.map e.hom = 𝟙 _ ∧
        ∀ v, SectorHom.toCLM e.hom v = (u X).symm.trans (u' X) v) :
    ∃ τ : F ≅ G, ∀ X, (∃ h, SectorObj.upperFunctor.map (τ.hom.app X) = eqToHom h) ∧
      ∃ h, SectorObj.lowerFunctor.map (τ.hom.app X) = eqToHom h := by
  choose e he₁ he₂ he using he
  obtain ⟨τ, hτ⟩ := exists_natIso (F := F) (G := G)
    (P := fun X => (⟨X.src, X.tgt, P X, X.defect, S X⟩ : SectorObj))
    (fun X => (hF (𝟙 X)).choose_spec.choose_spec.choose_spec.choose)
    (fun X => (hG (𝟙 X)).choose_spec.choose_spec.choose_spec.choose) e fun {X Y} f => by
      obtain ⟨k, κ, g, hX, hY, hk, hku, hkl, hκ, hg, hv⟩ := hF f
      obtain ⟨k', κ', g', hX', hY', hk', hku', hkl', hκ', hg', hv'⟩ := hG f
      obtain rfl := hQ f hκ hκ'
      obtain rfl := hg.unique hg'
      refine ⟨k, k', hk, hk', hom_ext_of_map ?_ ?_ (ContinuousLinearMap.ext fun w => ?_)⟩
      · rw [Functor.map_comp, Functor.map_comp, he₁, he₁, hku, hku']
        rfl
      · rw [Functor.map_comp, Functor.map_comp, he₂, he₂, hkl, hkl']
        rfl
      · obtain ⟨v, rfl⟩ := (u X).surjective w
        show SectorHom.toCLM (e Y).hom (k.toCLM _) = k'.toCLM (SectorHom.toCLM (e X).hom _)
        rw [he, he, hv]
        simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
        exact (hv' v).symm
  exact ⟨τ, fun X => ⟨hτ X ▸ exists_map_eq_eqToHom _ _ (he₁ X),
    hτ X ▸ exists_map_eq_eqToHom _ _ (he₂ X)⟩⟩

/-- Operators on a value, moved along an equality of objects. -/
theorem exists_unitary_of_eq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {a b : SectorObj} (h : a = b) {ι : Type*} {m : ι → (a ⟶ a)} {k : ι → (b ⟶ b)}
    (hk : ∀ i, m i ≫ eqToHom h = eqToHom h ≫ k i) {U : ι → V ≃ₗᵢ[ℂ] V}
    {w : V ≃ₗᵢ[ℂ] b.sector.sector.space} (hw : ∀ i v, (k i).toCLM (w v) = w (U i v)) :
    ∃ w : V ≃ₗᵢ[ℂ] a.sector.sector.space, ∀ i v, (m i).toCLM (w v) = w (U i v) := by
  subst h
  obtain rfl : m = k := funext fun i => by simpa using hk i
  exact ⟨w, hw⟩

/-- The values at automorphisms are the canonical unitaries over them, on any standard form of the
upper half. -/
theorem IsRead.exists_unitary (hF : IsRead O S Q u F) (X : DefectObj)
    (T : StandardForm (X.defect.net.alg standard).alg) :
    ∃ w : T.space ≃ₗᵢ[ℂ] (F.obj X).sector.sector.space,
      ∀ (f : X ⟶ X) (U : T.space ≃ₗᵢ[ℂ] T.space),
        IsCanonicalUnitary T T (f.iso.hom standard) U →
          ∀ v, SectorHom.toCLM (F.map f) (w v) = w (U v) := by
  obtain ⟨-, -, -, h, -⟩ := hF (𝟙 X)
  choose k _ g _ _ hk _ _ _ hg hv using fun f : X ⟶ X => hF f
  obtain ⟨Z, hZ⟩ := exists_isCanonicalUnitary T (O.standard X.defect)
    (NormalStarAlgHom.id (X.defect.net.alg standard).alg) Function.bijective_id
  obtain ⟨w, hw⟩ := exists_unitary_of_eq h
    (ι := {p : (X ⟶ X) × (T.space ≃ₗᵢ[ℂ] T.space) //
      IsCanonicalUnitary T T (p.1.iso.hom standard) p.2})
    (m := fun p => F.map p.1.1) (k := fun p => k p.1.1) (fun p => hk p.1.1) (U := fun p => p.1.2)
    (w := (Z.trans (O.vacuumIso X.defect)).trans (u X)) fun ⟨⟨f, U⟩, hU⟩ v => by
      obtain ⟨-, -, -, W, hW, hT⟩ := hg f
      have h : Z.trans W = U.trans Z :=
        (hZ.trans hW).unique (f.iso.bijective standard) (hU.trans hZ)
      refine (hv f _).trans (congrArg (u X) ((hT _).trans (congrArg (O.vacuumIso X.defect) ?_)))
      exact DFunLike.congr_fun h v
  exact ⟨w, fun f U hU => hw ⟨(f, U), hU⟩⟩

variable {Φ : ℝ → ℝ}

section Left

variable {u u' : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
  (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}

/-- **Along one collapse there is one functor of left identity sectors**, up to natural
isomorphisms over the identities of both defects. -/
theorem exists_iso_of_isLeftUnitFunctor (hF : IsLeftUnitFunctor O Φ u F)
    (hG : IsLeftUnitFunctor O Φ u' G) :
    ∃ τ : F ≅ G, ∀ X, (∃ h, SectorObj.upperFunctor.map (τ.hom.app X) = eqToHom h) ∧
      ∃ h, SectorObj.lowerFunctor.map (τ.hom.app X) = eqToHom h := by
  obtain ⟨l, r, hl, hr⟩ := exists_embs_of_isLeftCollapse hF.isCollapse
  obtain ⟨hu, hF⟩ := hF.twist
  obtain ⟨hu', hG⟩ := hG.twist
  exact IsRead.exists_iso (O := O) (P := fun X => O.comp (Defect.identity X.src) X.defect)
    (S := fun X => O.leftUnit X.defect) (u := fun X => u X.defect) (u' := fun X => u' X.defect)
    (Q := fun {X Y} f κ => IsFusedIso (O.fusion (Defect.identity X.src) X.defect)
      (O.fusion (Defect.identity Y.src) Y.defect) (identityFunctor.map f.src).iso f.iso κ)
    (fun {X Y} f κ κ' h h' => (existsUnique_fusedIso X.src.isConformal _ _ _ f.iso).unique h h')
    (fun f => hF f) (fun f => hG f) fun X => exists_sectorIso_of_fusion (O.fusion _ X.defect) _
      (fun x => symm_trans_comm ((hu X.defect).1 isUpper_standard isUpper_standard l hl x)
        ((hu' X.defect).1 isUpper_standard isUpper_standard l hl x))
      (fun y => symm_trans_comm ((hu X.defect).2.1 isUpper_standard isUpper_standard r hr y)
        ((hu' X.defect).2.1 isUpper_standard isUpper_standard r hr y))
      fun x => symm_trans_comm ((hu X.defect).2.2 isLower_standard_reverse le_rfl le_rfl x)
        ((hu' X.defect).2.2 isLower_standard_reverse le_rfl le_rfl x)

/-- The values of a functor of left identity sectors at automorphisms of a defect are the canonical
unitaries over them, on any standard form of the upper half. -/
theorem exists_unitary_of_isLeftUnitFunctor (hF : IsLeftUnitFunctor O Φ u F) (X : DefectObj)
    (T : StandardForm (X.defect.net.alg standard).alg) :
    ∃ w : T.space ≃ₗᵢ[ℂ] (F.obj X).sector.sector.space,
      ∀ (f : X ⟶ X) (U : T.space ≃ₗᵢ[ℂ] T.space),
        IsCanonicalUnitary T T (f.iso.hom standard) U →
          ∀ v, SectorHom.toCLM (F.map f) (w v) = w (U v) :=
  IsRead.exists_unitary (O := O) (P := fun X => O.comp (Defect.identity X.src) X.defect)
    (S := fun X => O.leftUnit X.defect) (u := fun X => u X.defect)
    (Q := fun {X Y} f κ => IsFusedIso (O.fusion (Defect.identity X.src) X.defect)
      (O.fusion (Defect.identity Y.src) Y.defect) (identityFunctor.map f.src).iso f.iso κ)
    (fun f => hF.twist.2 f) X T

end Left

section Right

variable {u u' : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
  (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}

/-- **Along one collapse there is one functor of right identity sectors**, up to natural
isomorphisms over the identities of both defects. -/
theorem exists_iso_of_isRightUnitFunctor (hF : IsRightUnitFunctor O Φ u F)
    (hG : IsRightUnitFunctor O Φ u' G) :
    ∃ τ : F ≅ G, ∀ X, (∃ h, SectorObj.upperFunctor.map (τ.hom.app X) = eqToHom h) ∧
      ∃ h, SectorObj.lowerFunctor.map (τ.hom.app X) = eqToHom h := by
  obtain ⟨l, r, ⟨-, hl, hr⟩, hu, hF⟩ := hF.exists_twist
  obtain ⟨l', r', ⟨-, hl', hr'⟩, hu', hG⟩ := hG.exists_twist
  obtain rfl : l = l' :=
    BiInterval.Emb.ext (funext fun t => Subtype.ext ((hl t).trans (hl' t).symm))
  obtain rfl : r = r' :=
    BiInterval.BlackEmb.ext (funext fun t => Subtype.ext ((hr t).trans (hr' t).symm))
  exact IsRead.exists_iso (O := O) (P := fun X => O.comp X.defect (Defect.identity X.tgt))
    (S := fun X => O.rightUnit X.defect) (u := fun X => u X.defect) (u' := fun X => u' X.defect)
    (Q := fun {X Y} f κ => IsFusedIso (O.fusion X.defect (Defect.identity X.tgt))
      (O.fusion Y.defect (Defect.identity Y.tgt)) f.iso (identityFunctor.map f.tgt).iso κ)
    (fun {X Y} f κ κ' h h' => (existsUnique_fusedIso X.tgt.isConformal _ _ f.iso _).unique h h')
    (fun f => hF f) (fun f => hG f) fun X => exists_sectorIso_of_fusion (O.fusion X.defect _) _
      (fun x => symm_trans_comm ((hu X.defect).1 x) ((hu' X.defect).1 x))
      (fun y => symm_trans_comm ((hu X.defect).2.1 y) ((hu' X.defect).2.1 y))
      fun x => symm_trans_comm ((hu X.defect).2.2 x) ((hu' X.defect).2.2 x)

/-- The values of a functor of right identity sectors at automorphisms of a defect are the canonical
unitaries over them, on any standard form of the upper half. -/
theorem exists_unitary_of_isRightUnitFunctor (hF : IsRightUnitFunctor O Φ u F) (X : DefectObj)
    (T : StandardForm (X.defect.net.alg standard).alg) :
    ∃ w : T.space ≃ₗᵢ[ℂ] (F.obj X).sector.sector.space,
      ∀ (f : X ⟶ X) (U : T.space ≃ₗᵢ[ℂ] T.space),
        IsCanonicalUnitary T T (f.iso.hom standard) U →
          ∀ v, SectorHom.toCLM (F.map f) (w v) = w (U v) := by
  obtain ⟨-, -, -, -, hF⟩ := hF.exists_twist
  exact IsRead.exists_unitary (O := O) (P := fun X => O.comp X.defect (Defect.identity X.tgt))
    (S := fun X => O.rightUnit X.defect) (u := fun X => u X.defect)
    (Q := fun {X Y} f κ => IsFusedIso (O.fusion X.defect (Defect.identity X.tgt))
      (O.fusion Y.defect (Defect.identity Y.tgt)) f.iso (identityFunctor.map f.tgt).iso κ)
    (fun f => hF f) X T

end Right

end FurtherNotions.ConformalNets
