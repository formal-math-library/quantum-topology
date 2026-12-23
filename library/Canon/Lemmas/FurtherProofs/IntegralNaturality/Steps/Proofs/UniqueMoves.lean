/-
Composites of moves between the vertices of a based manifold are unique.
-/
import Canon.Lemmas.FurtherProofs.IntegralNaturality.Steps.Proofs.SideReadings
import Canon.Lemmas.FurtherProofs.IntegralNaturality.Steps.Proofs.VertexObjects

/-!
# Uniqueness of composites of moves

Let the objects at the vertices of a based manifold be read from both sides in a theory of bends in
which towers agree, with isomorphisms for diffeomorphisms isotopic to the identity and for
stabilisations. Then any two composites of these isomorphisms between two vertices are equal.

## Main definitions

* `FurtherProofs.IntegralNaturality.VertexObjects.IsMoveComposite`: composites of moves.

## Main results

* `FurtherProofs.IntegralNaturality.VertexObjects.HasMoves.eq_of_isMoveComposite`: uniqueness.
-/

noncomputable section

open CategoryTheory Set Metric Topology Canon FloerAnalysis HeegaardFloer
open HeegaardFloer.Conjugation FurtherTheory.FloerNaturality StatementNotions
open FurtherProofs.FloerNaturality FurtherProofs.FloerNaturality.BasedSurface
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.IntegralNaturality.VertexObjects

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An isomorphism between two others whose continuation is trivial. -/
private theorem eq_trans_of_trans_eq_refl {C : Type*} [Category C] {A₁ A₂ B₁ B₂ B₃ : C}
    {m : A₁ ≅ A₂} (a : A₁ ≅ B₁) {c : A₂ ≅ B₂} {k : B₂ ≅ B₃} {b : B₃ ≅ A₂}
    (h : c ≪≫ k ≪≫ b = Iso.refl A₂) : m = a ≪≫ ((a.symm ≪≫ m ≪≫ c) ≪≫ k) ≪≫ b := by
  simp [h]

/-- Two composites, one after the other. -/
private theorem trans_symm_trans {C : Type*} [Category C] {A₁ A₂ A₃ B₁ B₂ B₃ : C} (a : A₁ ≅ B₁)
    (c : B₁ ≅ B₂) (b : A₂ ≅ B₂) (c' : B₂ ≅ B₃) (d : B₃ ≅ A₃) :
    (a ≪≫ c ≪≫ b.symm) ≪≫ b ≪≫ c' ≪≫ d = a ≪≫ (c ≪≫ c') ≪≫ d := by
  simp

variable {C : Type u} [Category.{v} C] {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {M : ModelTheory bodyPairs C} (A : VertexObjects f s M) {n n' n'' : FloerVertex X f s}

/-- Composites of the isomorphisms of diffeomorphisms isotopic to the identity and of
stabilisations, and of their inverses. -/
inductive IsMoveComposite : ∀ {n n' : FloerVertex X f s}, (A.obj n ≅ A.obj n') → Prop
  | along {n n' : FloerVertex X f s} {δ : BasedDiffeomorphism X X} {m : A.obj n ≅ A.obj n'}
    (hδ : δ.IsIsotopicToId) (h : n.side.image δ = n'.side) (hm : A.IsAlong δ m) : IsMoveComposite m
  | stabilisation {n n' : FloerVertex X f s} {K : StabilisationDatum n.diagram n.path} {ε : ℝ}
    {J' : n'.diagram.StructurePath} {m : A.obj n ≅ A.obj n'}
    (hK : IsStretchedStabilisation K ε n'.diagram J') (hm : A.IsStabilisation K ε J' m) :
    IsMoveComposite m
  | symm {n n' : FloerVertex X f s} {m : A.obj n ≅ A.obj n'} (hm : IsMoveComposite m) :
    IsMoveComposite m.symm
  | trans {n n' n'' : FloerVertex X f s} {m : A.obj n ≅ A.obj n'} {m' : A.obj n' ≅ A.obj n''}
    (hm : IsMoveComposite m) (hm' : IsMoveComposite m') : IsMoveComposite (m ≪≫ m')

variable {A}

/-- A functor of steps read on the other sides is natural when the functor is. -/
theorem isNatural_otherSides {S : SideFunctor X C} (h : S.IsNatural) :
    (otherSides S).IsNatural where
  carry_of_keep hΨ h0 hU hd := h.carry_of_keep hΨ h0 (fun t => image_otherSide (hU t)) hd
  isBend_restr {_ _ ψ _} hψ hw hφ _ hO h' := h.isBend_restr (ψ := turnedChart ψ)
    (isBendIn_turnedChart hψ) hw hφ hO (isBendIn_turnedChart h')
  isBend_carry {_ _ _ _ ψ _} hψ hw hφ d hd hU hV := h.isBend_carry (ψ := turnedChart ψ)
    (isBendIn_turnedChart hψ) hw hφ d hd (image_otherSide hU) (image_otherSide hV)

namespace HasMoves

variable (H : A.HasMoves)
include H

/-- The isomorphism between the objects at two vertices over one side. -/
theorem exists_iso (h : n.side = n'.side) :
    ∃ m : A.obj n ≅ A.obj n', A.IsAlong (BasedDiffeomorphism.id X) m :=
  H.exists_isAlong (BasedDiffeomorphism.isIsotopicToId_id X)
    ((BasedSide.ext (image_id _)).trans h)

/-- The object at a vertex is that of its side. -/
def vertexIso (n : FloerVertex X f s) : A.obj n ≅ H.steps.obj n.side :=
  (H.exists_iso (side_vertexOver n.side).symm).choose

/-- It belongs to the identity. -/
theorem isAlong_vertexIso (n : FloerVertex X f s) :
    A.IsAlong (BasedDiffeomorphism.id X) (H.vertexIso n) :=
  (H.exists_iso (side_vertexOver n.side).symm).choose_spec

/-- **Composites of moves are composites of steps.** -/
theorem exists_isCompositeOff {m : A.obj n ≅ A.obj n'} (hm : A.IsMoveComposite m) :
    ∃ c : H.steps.obj n.side ≅ H.steps.obj n'.side,
      H.steps.IsCompositeOff (fun _ => True) ∅ c ∧
        m = H.vertexIso n ≪≫ c ≪≫ (H.vertexIso n').symm := by
  have hi := BasedDiffeomorphism.isIsotopicToId_id X
  have hid : ∀ W : BasedSide X, W.image (BasedDiffeomorphism.id X) = W := fun W =>
    BasedSide.ext (image_id _)
  induction hm with
  | @along n n' δ m hδ h hm =>
    have h' : δ.toDiffeomorph '' n.side.carrier = n'.side.carrier := congrArg BasedSide.carrier h
    refine ⟨H.steps.carry δ hδ h', .carry δ hδ trivial trivial h' (by simp), ?_⟩
    exact H.unique hδ h hm (((H.isAlong_vertexIso n).trans H.nonempty
      ((H.isAlong_carry hδ h').trans H.nonempty (H.isAlong_vertexIso n').symm hδ
        (image_side_vertexOver h')) hi ((hid _).trans (side_vertexOver _).symm)).congr fun x => rfl)
  | @stabilisation n n' K ε J' m hK hm =>
    obtain ⟨ψ, V, d, hψ, hw, hV, hp, hd, hr⟩ := exists_isBendIn_of_isStretchedStabilisation hK
    obtain ⟨c, hc⟩ := H.exists_isAlong hd (hV.trans (side_vertexOver V).symm : n'.side.image d = _)
    have hdi := isIsotopicToId_inv hd
    have hV' : d.inv.toDiffeomorph '' V.carrier = n'.side.carrier := by
      rw [← hV]
      refine (image_image _ _ _).trans ?_
      exact (image_congr fun x _ => d.inv_apply_apply x).trans (image_id _)
    have hp' : IsPlacedIn ((BasedDiffeomorphism.id X).toDiffeomorph ''
        (ψ.symm '' closedBall 0 128)) K ε n'.diagram J' := by
      rwa [show (BasedDiffeomorphism.id X).toDiffeomorph '' (ψ.symm '' closedBall 0 128) =
        ψ.symm '' closedBall 0 128 from image_id _]
    have key : c ≪≫ H.steps.carry d.inv hdi hV' ≪≫ (H.vertexIso n').symm = Iso.refl _ :=
      H.unique hi (hid _) ((hc.trans H.nonempty ((H.isAlong_carry hdi hV').trans H.nonempty
        (H.isAlong_vertexIso n').symm hdi (image_side_vertexOver hV')) hd
          (hV.trans (side_vertexOver V).symm)).congr fun x => (d.inv_apply_apply x).symm)
        (isAlong_refl fun _ => rfl)
    refine ⟨((H.vertexIso n).symm ≪≫ m ≪≫ c) ≪≫ H.steps.carry d.inv hdi hV',
      .trans (.bend trivial trivial hψ hw (by simp) ⟨n, n', K, ε, J', BasedDiffeomorphism.id X, d,
        _, m, c, hi, hd, hid _, hV, hp', hr, (H.isAlong_vertexIso n).symm.congr fun _ => rfl, hm,
        hc, rfl⟩) (.carry d.inv hdi trivial trivial hV' (by simp)), ?_⟩
    exact eq_trans_of_trans_eq_refl _ key
  | symm _ ih =>
    obtain ⟨c, hc, rfl⟩ := ih
    exact ⟨c.symm, hc.symm, by simp⟩
  | trans _ _ ih ih' =>
    obtain ⟨c, hc, rfl⟩ := ih
    obtain ⟨c', hc', rfl⟩ := ih'
    exact ⟨c ≪≫ c', hc.trans hc', trans_symm_trans _ _ _ _ _⟩

/-- The functor of steps, read through the diagrams. -/
theorem nonempty_sideReading : Nonempty (SideReading H.steps M.toBendTheory) := by
  refine ⟨FurtherProofs.IntegralNaturality.sideReading H.nonempty (vertexOver f s) side_vertexOver
    (fun U => (nonempty_vertexReading (H.genus_pos _) (H.nonempty _)).some) (fun U => A.reading _)
    (fun δ hδ h => (H.isAlong_carry hδ h).reading) fun {U V ψ φ} hφ => ?_⟩
  obtain ⟨n, n', K, ε, J', α, δ, i, m, c, hα, hδ, hUn, hVn, hp, hr, hi, hm, hc, rfl⟩ := hφ
  exact .intro (pushesForward_of_isIsotopicToId hα s) (pushesForward_of_isIsotopicToId hδ s) hp
    (by rw [side_vertexOver, hUn]) (by rw [side_vertexOver, hVn]) hr hi.reading hm.reading
    hc.reading

/-- The functor of steps on the other sides, read through the conjugate diagrams. -/
theorem nonempty_sideReading_otherSides :
    Nonempty (SideReading (otherSides H.steps) M.toBendTheory) := by
  have hs : ∀ n : FloerVertex X f s, (conjugateVertex rfl n).side = otherSide n.side :=
    side_conjugateVertex rfl
  have ho : ∀ {U V : BasedSide X} {δ : BasedDiffeomorphism X X}, U.image δ = V →
      (otherSide U).image δ = otherSide V := fun h =>
    BasedSide.ext (image_otherSide (congrArg BasedSide.carrier h))
  have hne := nonempty_conj H.nonempty
  refine ⟨FurtherProofs.IntegralNaturality.sideReading hne
    (fun U => conjugateVertex rfl (vertexOver f s (otherSide U)))
    (fun U => by rw [hs, side_vertexOver, otherSide_otherSide])
    (fun U => (nonempty_vertexReading (n := conjugateVertex rfl (vertexOver f s (otherSide U)))
      (H.genus_pos (vertexOver f s (otherSide U))) (hne _)).some)
    (fun U => A.conjReading _)
    (fun δ hδ h => (H.isAlong_carry hδ (image_otherSide h)).conjReading) fun {U V ψ φ} hφ => ?_⟩
  obtain ⟨n, n', K, ε, J', α, δ, i, m, c, hα, hδ, hUn, hVn, hp, hr, hi, hm, hc, rfl⟩ := hφ
  have hball : (turnedChart ψ).symm '' closedBall 0 128 = ψ.symm '' closedBall 0 128 := by
    show (ψ.symm ∘ turn.symm) '' _ = _
    rw [image_comp, turn.symm.image_closedBall, map_zero]
  rw [hball] at hp hr
  exact .intro (pushesForward_of_isIsotopicToId hα _) (pushesForward_of_isIsotopicToId hδ _)
    hp.conjugate (by rw [hs, hs, side_vertexOver, ← ho hUn])
    (by rw [hs, hs, side_vertexOver, ho hVn]) hr hi.conjReading hm.conjReading hc.conjReading

/-- **Composites of moves are unique.** -/
theorem eq_of_isMoveComposite (hT : M.toBendTheory.TowersAgree) {m m' : A.obj n ≅ A.obj n'}
    (hm : A.IsMoveComposite m) (hm' : A.IsMoveComposite m') : m = m' := by
  obtain ⟨R⟩ := H.nonempty_sideReading
  obtain ⟨R'⟩ := H.nonempty_sideReading_otherSides
  have hpar := isSimpleOffParallels_of_lower (R.isSimpleOffLower hT H.isNatural_steps)
    (R'.isSimpleOffLower hT (isNatural_otherSides H.isNatural_steps))
  obtain ⟨c, hc, rfl⟩ := H.exists_isCompositeOff hm
  obtain ⟨c', hc', rfl⟩ := H.exists_isCompositeOff hm'
  obtain rfl := (isSimpleOff_of_parallels hpar H.isLocal_steps H.isNatural_steps _ _ n.side).unique
    hc hc'
  rfl

end HasMoves

end FurtherProofs.IntegralNaturality.VertexObjects

end
