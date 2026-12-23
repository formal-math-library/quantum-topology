/-
The flip of the two sides of a surface is that of its pair of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.CarriedTowers
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.FacedFlips
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.LensPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Flip

/-!
# The faces of a lens

The boundary of the complement of a lens is a double of the surface whose faces are those of the
lens. So the composite of steps from the other side of the surface to the side, which goes around
the lens, is the flip of the pair of handlebodies.

## Main definitions

* `FurtherProofs.FloerNaturality.SideReading.Lens.IsFaced`: the faces of a double are those of a
  lens.

## Main results

* `FurtherProofs.FloerNaturality.HasFaces.move_towerPair`: the pair at the end of a tower on a
  face;
* `FurtherProofs.FloerNaturality.HasFaces.exists_flip`: the two flips.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis FurtherTheory.FloerNaturality FundamentalGroup
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- Two morphisms that are joined by two towers agree. -/
theorem BendTheory.comp_eq_of_flips {C : Type u} [Category.{v} C] {T : BendTheory C}
    {F F' D D₁ : BasedSurface} {Θ : Diffeo D D₁} {t : Tower F D} {t' : Tower F' D}
    {P : T.Pair F} {P' : T.Pair F'} {Q : T.Pair D₁}
    (h : T.towerPair t P = T.towerPair t' P') (hP : T.move Θ (T.towerPair t P) = Q)
    (hP' : T.move Θ (T.towerPair t' P') = Q) {A B B' : C} {a : A ⟶ T.obj P} {j : A ⟶ B'}
    {φ : B' ⟶ B} {i : B ⟶ T.obj P} {i' : B' ⟶ T.obj P'} {ϑ : T.obj P ⟶ T.obj P'}
    {κ : T.obj P ⟶ T.obj P} (hφ : φ ≫ i ≫ (T.towerBend t P).hom ≫ (T.map Θ hP).hom =
      i' ≫ (T.towerBend t' P').hom ≫ (T.map Θ hP').hom)
    (hκ : κ ≫ (T.towerBend t P).hom ≫ eqToHom (congrArg T.obj h) = ϑ ≫ (T.towerBend t' P').hom)
    (ha : a ≫ ϑ = j ≫ i') : j ≫ φ ≫ i = a ≫ κ := by
  have h1 : ∀ {A B : T.Pair D} (e : A = B) (h : T.move Θ A = Q) (h' : T.move Θ B = Q),
      eqToHom (congrArg T.obj e) ≫ (T.map Θ h').hom = (T.map Θ h).hom := by
    rintro A _ rfl _ _
    simp
  rw [← cancel_mono ((T.towerBend t P).hom ≫ (T.map Θ hP).hom)]
  simp only [Category.assoc]
  rw [hφ, ← reassoc_of% ha, ← reassoc_of% hκ, h1 h hP hP']

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {V : BasedSide X} {M : ModelTheory bodyPairs C} {R : SideReading S M.toBendTheory} {L : R.Lens V}
  {F F' D : BasedSurface} {σ : F' → F} {O : Set F} {u : F → D} {v : F' → D}
  {p q : FundamentalGroup D D.point →* FundamentalGroup F F.point}
  {p' q' : FundamentalGroup D D.point →* FundamentalGroup F' F'.point} {U : Body D}

/-- **The pair at the end of a tower on the upper face** is that of the complement of the lens. -/
theorem HasFaces.move_towerPair (hF : HasFaces σ O u v p q p' q' U) {θ : Diffeo F (R.surface V)}
    {Θ : Diffeo D (R.surface L.side)} (hO : ∀ x ∈ O, 0 < L.height (θ x))
    (hu : ∀ x ∈ O, R.incl L.side (Θ (u x)) = L.flow (2 + 2 * L.height (θ x)) (R.incl V (θ x)))
    (hv : ∀ y, σ y ∈ O → R.incl L.side (Θ (v y)) = R.incl V (θ (σ y)))
    {s : Diffeo F.reverse F'} (hs : ∀ x, σ (s x) = x) {P : BodyPair F} (hP : P.IsTorsion)
    (hPV : P.move θ = R.pair V) (hQ : BodyPair.IsTorsion (R.pair L.side))
    (hU : BodyPair.upper (R.pair L.side) = U.map Θ.loops) (hPO : Body.IsIn O P.lower) {X : Body F}
    [X.Normal] (hX : P.upper = X) {t : Tower F D} (ht : t.IsOnFace O u p q U X) :
    M.toBendTheory.move Θ (M.toBendTheory.towerPair t P) = R.pair L.side := by
  have hl : P.lower.map θ.loops = BodyPair.lower (R.pair V) := congrArg BodyPair.lower hPV
  have hu' : P.upper.map θ.loops = BodyPair.upper (R.pair V) := congrArg BodyPair.upper hPV
  have hΘ : ∀ {δ : SimpleClosedCurve (𝓡 2) D}, (BodyPair.lower (R.pair L.side)).Bounds
      (δ.mapDiffeomorph Θ.toDiffeomorph) →
        (BodyPair.lower (BodyPair.move Θ.symm (R.pair L.side))).Bounds δ := fun {δ} h => by
    refine (Body.bounds_map_iff (BodyPair.normal_lower (R.pair L.side)) Θ.symm ?_).2 h
    rw [SimpleClosedCurve.range_mapDiffeomorph, image_image]
    exact (image_congr fun x _ => Θ.toDiffeomorph.symm_apply_apply x).trans (image_id' _)
  refine M.toBendTheory.move_symm_eq (g := Θ.symm) (Eq.symm ?_)
  obtain ⟨n, a, ha, haO, ht⟩ := ht
  have hca := hF.upper.isCircleSystem (c := circleSet a) (IsSystem.isCircleSystem
    ⟨ha.isOfSystem.1, ha.isOfSystem.2.1, ha.isOfSystem.2.2.1⟩) (forall_mem_range.2 haO)
  refine ht.towerPair_eq M hca (α := MonoidHom.fst _ _) rfl hP hX (hQ.move Θ.symm) ?_ ?_ ?_
  · show (BodyPair.upper (R.pair L.side)).map Θ.symm.loops = U
    rw [hU, Subgroup.map_map, Θ.loops_symm_comp, Subgroup.map_id]
  · rintro γ ⟨_, ⟨i, rfl⟩, hγ⟩
    obtain ⟨δ, hδ, hr⟩ := hF.upper.exists_range_eq (haO i)
    have h1 : ∀ t, a i t ∈ O := fun t => haO i ⟨t, rfl⟩
    refine Body.Bounds.of_range_eq (γ := δ) (hΘ (L.bounds_upperCopy
      (γ := (a i).mapDiffeomorph θ.toDiffeomorph) ⟨fun t => hO _ (h1 t), fun t => ?_⟩ ?_))
      (hr.trans hγ)
    · exact (congrArg (fun x => R.incl L.side (Θ x)) (hδ t)).trans (hu _ (h1 t))
    · refine (congrArg (Body.Bounds · _) hu').mp ((Body.bounds_map_iff P.normal_upper θ
        ((a i).range_mapDiffeomorph _).symm).2 ?_)
      rw [hX]
      exact ha.isOfSystem.2.2.2.2.1 i
  · intro W hW h
    obtain ⟨n', a', ha', haO'⟩ := hPO
    refine ha'.isOfSystem.2.2.2.2.2 _ hW fun i => ?_
    have h1 : ∀ t, a' i t ∈ O := fun t => haO' i ⟨t, rfl⟩
    have h2 : ((a' i).mapDiffeomorph s.toDiffeomorph).range ⊆ σ ⁻¹' O := by
      rintro _ ⟨t, rfl⟩
      show σ (s (a' i t)) ∈ O
      rw [hs]
      exact h1 t
    obtain ⟨δ, hδ, hr⟩ := hF.lower.exists_range_eq h2
    refine (hF.bounds_lower hW h2 (γ := a' i) (fun t => (hs _).symm) hδ).1 (h δ ?_ (hΘ ?_))
    · rw [hr, ← image_sUnion]
      exact hF.disjoint.symm.mono (image_mono h2) (image_mono (sUnion_subset
        (forall_mem_range.2 haO)))
    · refine L.bounds_lowerCopy (γ := (a' i).mapDiffeomorph θ.toDiffeomorph)
        (fun t => hO _ (h1 t)) (fun t => ?_) ((congrArg (Body.Bounds · _) hl).mp
          ((Body.bounds_map_iff P.normal_lower θ ((a' i).range_mapDiffeomorph _).symm).2
            (ha'.isOfSystem.2.2.2.2.1 i)))
      refine (congrArg (fun x => R.incl L.side (Θ x)) (hδ t)).trans ((hv _ (h2 ⟨t, rfl⟩)).trans ?_)
      exact congrArg (fun x => R.incl V (θ x)) (hs _)

variable (L) in
/-- The double `D` of `F` is the boundary of the complement of the lens, in coordinates given by the
diffeomorphisms `θ`, `θ'` and `Θ`, and its faces and maps are those of the lens. -/
structure SideReading.Lens.IsFaced (c : ℝ) (σ : F' → F) (O : Set F) (u : F → D) (v : F' → D)
    (p q : FundamentalGroup D D.point →* FundamentalGroup F F.point)
    (p' q' : FundamentalGroup D D.point →* FundamentalGroup F' F'.point) (U : Body D)
    (θ : Diffeo F (R.surface V)) (θ' : Diffeo F' (R.surface (otherSide V)))
    (Θ : Diffeo D (R.surface L.side)) : Prop where
  /-- The number `c` bounds the heights of the hole. -/
  pos : 0 < c
  /-- The hole is in a disc. -/
  exists_disc : ∃ d : EuclideanSpace ℝ (Fin 2) → R.surface V, Topology.IsOpenEmbedding d ∧
    ∀ x, L.height x ≤ c → x ∈ range d
  /-- The open part of the surface that the faces contain. -/
  mem_iff : ∀ x, x ∈ O ↔ c < L.height (θ x)
  /-- The upper face. -/
  upper : ∀ x ∈ O, R.incl L.side (Θ (u x)) = L.flow (2 + 2 * L.height (θ x)) (R.incl V (θ x))
  /-- The lower face. -/
  lower : ∀ y, σ y ∈ O → R.incl L.side (Θ (v y)) = R.incl V (θ (σ y))
  /-- The maps to the surface. -/
  exists_collapse : ∃ (p₁ q₁ : C(R.surface L.side, R.surface V)) (h : L.IsCollapse p₁ q₁),
    (mapOfEq p₁ h.map_point.1).comp Θ.loops = θ.loops.comp p ∧
      (mapOfEq q₁ h.map_point.2).comp Θ.loops = θ.loops.comp q
  /-- The maps to the boundary of the other side. -/
  exists_upperCollapse : ∃ (σ₁ : R.surface (otherSide V) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R.surface V)
    (p₁ q₁ : C(R.surface L.side, R.surface (otherSide V))) (h : L.IsUpperCollapse c σ₁ p₁ q₁),
    (∀ y, R.incl V (σ₁ y) = R.incl (otherSide V) y) ∧ (∀ y, σ₁ (θ' y) = θ (σ y)) ∧
      (mapOfEq p₁ h.map_point.1).comp Θ.loops = θ'.loops.comp p' ∧
        (mapOfEq q₁ h.map_point.2).comp Θ.loops = θ'.loops.comp q'
  /-- The loops that die in the lens. -/
  map_body : BodyPair.upper (R.pair L.side) = U.map Θ.loops

variable {N : SurgeryModel bodySurgeries M} {c : ℝ} {θ : Diffeo F (R.surface V)}
    {θ' : Diffeo F' (R.surface (otherSide V))} {Θ : Diffeo D (R.surface L.side)}

/-- **The flip of the two sides is the flip of the pair.** -/
theorem HasFaces.exists_flip (hF : HasFaces σ O u v p q p' q' U)
    (hL : L.IsFaced c σ O u v p q p' q' U θ θ' Θ) {s : Diffeo F.reverse F'}
    (hs : ∀ x, σ (s x) = x) (hT : M.toBendTheory.TowersAgree) (hT' : M.toBendTheory.Commutes)
    (hB : M.toBendTheory.BirthsAgree) (hn : S.IsNatural) {P : BodyPair F} (hP : P.IsTorsion)
    (hQ : BodyPair.IsTorsion (R.pair L.side)) (hPO : Body.IsIn O P.lower)
    (hPO' : Body.IsIn O P.upper) (e : BodyPair.move θ.symm (R.pair V) = P)
    (e' : BodyPair.move θ'.symm (R.pair (otherSide V)) = P.turn.move s) :
    ∃ φ : S.obj (otherSide V) ≅ S.obj V, S.IsCompositeOff (fun _ => True) ∅ φ ∧
      ∀ {ϑ : N.toSurgeryTheory.obj P ≅ N.toSurgeryTheory.obj (P.turn.move s)}
        {κ : N.toSurgeryTheory.obj P ⟶ N.toSurgeryTheory.obj P},
        IsFlip σ O u v p q p' q' U N ϑ κ →
        ∀ {A : C} {a : A ⟶ N.toSurgeryTheory.obj P} {j : A ⟶ S.obj (otherSide V)},
          a ≫ ϑ.hom = j ≫ R.hom (otherSide V) ≫ (M.toBendTheory.map θ'.symm e').hom →
          j ≫ φ.hom ≫ R.hom V ≫ (M.toBendTheory.map θ.symm e).hom = a ≫ κ := by
  have h1 : (M.toBendTheory.upper (R.pair V)).Normal := BodyPair.normal_upper (R.pair V)
  have h2 : (M.toBendTheory.upper (R.pair (otherSide V))).Normal :=
    BodyPair.normal_upper (R.pair (otherSide V))
  have h3 := P.normal_upper
  have h4 := (P.turn.move s).normal_upper
  obtain ⟨d, hd, hdL⟩ := hL.exists_disc
  obtain ⟨p₁, q₁, hp₁, hp, hq⟩ := hL.exists_collapse
  obtain ⟨σ₁, p₁', q₁', hp₁', hσ₁, hθ', hp', hq'⟩ := hL.exists_upperCollapse
  obtain ⟨φ, hφ, hφt⟩ := L.exists_flip hT hn hL.pos hσ₁ hd hdL
  refine ⟨φ, hφ, fun {ϑ κ} hκ {A b j} hb => ?_⟩
  have hU : ∃ (g : ℕ) (c : Fin g → SimpleClosedCurve (𝓡 2) D), U.IsCompleteSystem c := by
    obtain ⟨g, b, hb⟩ := BodyPair.exists_upper (BodyPair.move Θ.symm (R.pair L.side))
    have h5 : (BodyPair.upper (R.pair L.side)).map Θ.symm.loops = U := by
      rw [hL.map_body, Subgroup.map_map, Θ.loops_symm_comp, Subgroup.map_id]
    exact ⟨g, b, h5 ▸ hb⟩
  obtain ⟨n, a, ha, haO⟩ := hPO'
  obtain ⟨t, ht⟩ := hF.upper.exists_isOnFace (P := P) hT' hB hU rfl ha haO
  obtain ⟨t', ht'⟩ := hF.exists_isOnFace hs hT' hB hU hPO rfl
  have eV : P.move θ = R.pair V := M.toBendTheory.move_symm_eq (g := θ.symm) e
  have eV' : (P.turn.move s).move θ' = R.pair (otherSide V) :=
    M.toBendTheory.move_symm_eq (g := θ'.symm) e'
  have h := hF.towerPair_eq M hs hP rfl rfl ht ht'
  have hΘ : M.toBendTheory.move Θ (M.toBendTheory.towerPair t P) = R.pair L.side :=
    hF.move_towerPair (fun x hx => hL.pos.trans ((hL.mem_iff x).1 hx)) hL.upper hL.lower hs hP eV hQ
      hL.map_body hPO rfl ht
  have hΘ' : M.toBendTheory.move Θ (M.toBendTheory.towerPair t' (P.turn.move s)) = R.pair L.side :=
    (congrArg (M.toBendTheory.move Θ) h).symm.trans hΘ
  have hc := (M.toBendTheory.towerPair_carried (t := t) (Θ := Θ) e).trans hΘ
  have hc' := (M.toBendTheory.towerPair_carried (t := t') (Θ := Θ) e').trans hΘ'
  have h5 := hφt hp₁ hp₁' hc hc' (Tower.IsOver.carried (X₁ := M.toBendTheory.upper (R.pair V))
      (fun x hx => (congrArg BodyPair.upper eV).le ⟨x, hx, rfl⟩) hp hq (ht.isOver hF.upper)) ?_
    (Tower.IsOver.carried (X₁ := M.toBendTheory.upper (R.pair (otherSide V)))
      (fun x hx => (congrArg BodyPair.upper eV').le ⟨x, hx, rfl⟩) hp' hq' (ht'.isOver hF.lower)) ?_
  · rw [M.toBendTheory.towerBend_carried e hc hΘ, M.toBendTheory.towerBend_carried e' hc' hΘ'] at h5
    exact M.toBendTheory.comp_eq_of_flips (i := R.hom V ≫ (M.toBendTheory.map θ.symm e).hom)
      (i' := R.hom (otherSide V) ≫ (M.toBendTheory.map θ'.symm e').hom) h hΘ hΘ'
        (by simpa only [Iso.trans_hom, Category.assoc] using h5) (hκ rfl rfl ht ht' h) hb
  · intro G _ ψ hψ hk
    refine Tower.Extends.carried ((ht.extends_iff hF.upper (hψ.comp Θ)).2 fun γ hγ hb => ?_)
    obtain ⟨δ, hδ, hr⟩ := hF.upper.exists_range_eq hγ
    have h6 : ∀ t, γ t ∈ O := fun t => hγ ⟨t, rfl⟩
    have h7 := hk (γ.mapDiffeomorph θ.toDiffeomorph) (δ.mapDiffeomorph Θ.toDiffeomorph)
      ⟨fun t => hL.pos.trans ((hL.mem_iff _).1 (h6 t)), fun t =>
        (congrArg (fun x => R.incl L.side (Θ x)) (hδ t)).trans (hL.upper _ (h6 t))⟩
      ((congrArg (Body.Bounds · _) (congrArg BodyPair.upper eV)).mp
        ((Body.bounds_map_iff P.normal_upper θ (γ.range_mapDiffeomorph _).symm).2 hb))
    rw [SimpleClosedCurve.range_mapDiffeomorph] at h7
    rw [← hr]
    exact h7.comap Θ.toDiffeomorph.continuous
  · intro G _ ψ hψ hk
    refine Tower.Extends.carried ((ht'.extends_iff hF.lower (hψ.comp Θ)).2 fun γ hγ hb => ?_)
    obtain ⟨δ, hδ, hr⟩ := hF.lower.exists_range_eq hγ
    have h6 : ∀ t, σ (γ t) ∈ O := fun t => hγ ⟨t, rfl⟩
    have h7 := hk (γ.mapDiffeomorph θ'.toDiffeomorph) (δ.mapDiffeomorph Θ.toDiffeomorph)
      ⟨fun t => ((hL.mem_iff _).1 (h6 t)).trans_eq (congrArg L.height (hθ' _).symm), fun t =>
        (congrArg (fun x => R.incl L.side (Θ x)) (hδ t)).trans ((hL.lower _ (h6 t)).trans
          (congrArg (R.incl V) (hθ' _).symm))⟩
      ((congrArg (Body.Bounds · _) (congrArg BodyPair.upper eV')).mp
        ((Body.bounds_map_iff (P.turn.move s).normal_upper θ'
          (γ.range_mapDiffeomorph _).symm).2 hb))
    rw [SimpleClosedCurve.range_mapDiffeomorph] at h7
    rw [← hr]
    exact h7.comap Θ.toDiffeomorph.continuous

end FurtherProofs.FloerNaturality

end
