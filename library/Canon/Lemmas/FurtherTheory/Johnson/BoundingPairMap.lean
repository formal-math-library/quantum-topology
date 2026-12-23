/-
A bounding pair map in a marking, in the Torelli group.
-/
import Canon.Lemmas.FurtherTheory.Johnson.CircleMaps
import Canon.Lemmas.StableMappingClass.BoundingPair.PairBasis
import Canon.Lemmas.StableMappingClass.BoundingPair.PairCurves
import Canon.Lemmas.StableMappingClass.BoundingPair.PairMap
import Canon.Lemmas.StableMappingClass.BoundingPair.PairModel
import Canon.Lemmas.StableMappingClass.BoundingPair.SeparatingPair
import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction
import Canon.Lemmas.StableMappingClass.SeparatingCurve.SplitAction
import Canon.Lemmas.StableMappingClass.SeparatingCurve.TwistConjugation
import Canon.Lemmas.Surface.SymplecticForm
import Canon.Lemmas.Surface.TwistTransvection.Twist

/-!
# A bounding pair map read in a marking

On a surface of type `(k + 2, 1, 0)` take the standard pair of annuli which cuts off a torus with
two holes. One of the two products of the twist of the one annulus with a power `± 1` of the twist
of the other changes no winding of a map to the circle: the two dual maps have the same class up
to sign. So it lies in the Torelli group, and in a boundary frame adapted to the pair it acts as
the bounding pair map of the last two handles or its inverse.

## Main results

* `FurtherTheory.Johnson.exists_torelli_markedAction_eq_bpMap`: some boundary frame and element of
  the Torelli group realise the bounding pair map.
-/

open Set Function Topology Bruschlinsky FundamentalGroup
open scoped Manifold ContDiff commutatorElement
open Surface (IsOfType Mod diffeoGroup torelliGroup surfaceRelator)
open StableMappingClass (firstHandles lastHandles pairWord markedAction)
open StableMappingClass.Torelli (HandleFree bpMap pivotWord handleA handleB)

noncomputable section

namespace FurtherTheory.Johnson

/-- Some homomorphism kills the last generator and not the word of the second curve. -/
private theorem exists_hom_pairWord_ne_one (k : ℕ) :
    ∃ Ψ : HandleFree (k + 2) →* Equiv.Perm (Fin 3),
      Ψ (lastHandles k 2 (FreeGroup.of (Sum.inr 1))) = 1 ∧ Ψ (pairWord k) ≠ 1 := by
  refine ⟨FreeGroup.lift (Sum.elim (Fin.addCases (fun _ => 1) ![Equiv.swap 0 1, 1])
    (Fin.addCases (fun _ => 1) ![Equiv.swap 1 2, 1])), ?_, ?_⟩
  · simp [lastHandles]
  · simp only [pairWord, lastHandles, map_mul, map_inv, FreeGroup.map.of, Sum.map_inl,
      Sum.map_inr, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr, Fin.addCases_right]
    decide

/-- A power `± 1` of an automorphism fixes what it fixes. -/
private theorem zpow_apply_eq_self {G : Type*} [Group G] (A : MulAut G) (σ : ℤˣ) {z : G}
    (h : A z = z) : (A ^ (σ : ℤ)) z = z := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using h
  · rw [Units.val_neg, Units.val_one, zpow_neg_one]
    exact (MulEquiv.symm_apply_eq A).2 h.symm

/-- A set off two curves with two components is not preconnected. -/
private theorem not_isPreconnected_of_card_eq_two {X : Type*} [TopologicalSpace X] {A : Set X}
    (h : Nat.card (ConnectedComponents ↥A) = 2) : ¬ IsPreconnected A := fun hA => by
  have := isPreconnected_iff_preconnectedSpace.1 hA
  have : Nat.card (ConnectedComponents ↥A) ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.2 inferInstance
  omega

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {x₀ : S}

/-- The map of a diffeomorphism which is the right twist of an annulus, or of a power `± 1` of
it, on the classes of maps to the circle. -/
private theorem pullback_twist_zpow {e : C(Circle × Icc (0 : ℝ) 1, S)} (he : IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) e p))
    {f : diffeoGroup o (∅ : Set S)}
    (hfe : ∀ p, (f : S ≃ₜ S) (e p) = e (_root_.Surface.AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ range e → (f : S ≃ₜ S) x = x) {d : C(S, Circle)}
    (hd : ∀ p, d (e p) = Circle.exp (2 * Real.pi * _root_.Surface.AnnulusTwist.profile p.2))
    (hdo : ∀ x, x ∉ range e → d x = 1) (σ : ℤˣ) (b : H1 S) :
    pullback (((f ^ (σ : ℤ) : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S)) b =
      b + ((σ : ℤ) * degree (_root_.Surface.core e) b) • cls d := by
  have hpos : ∀ c : H1 S, pullback ((f : S ≃ₜ S) : C(S, S)) c =
      c + degree (_root_.Surface.core e) c • cls d := fun c => by
    obtain ⟨u, rfl⟩ := cls_surjective c
    exact _root_.Surface.cls_comp_twist he hsm hbij hfe hfo hd hdo u
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [Units.val_one, zpow_one, one_mul]
    exact hpos b
  · rw [Units.val_neg, Units.val_one, zpow_neg_one, neg_one_mul, neg_smul]
    set c := pullback (((f⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S)) b
    have hc : pullback ((f : S ≃ₜ S) : C(S, S)) c = b := by
      rw [← pullback_comp]
      refine (congrArg (fun F => pullback F b) (ContinuousMap.ext fun x => ?_)).trans
        (pullback_id b)
      exact (f : S ≃ₜ S).symm_apply_apply x
    have hd0 : degree (_root_.Surface.core e) (cls d) = 0 := by
      rw [degree_cls, show d.comp (_root_.Surface.core e) = ContinuousMap.const Circle
        (Circle.exp (2 * Real.pi * _root_.Surface.AnnulusTwist.profile (1 / 2))) from
          ContinuousMap.ext fun z => hd _, Circle.degree_const]
    have h : b = c + degree (_root_.Surface.core e) c • cls d := hc.symm.trans (hpos c)
    have hdeg : degree (_root_.Surface.core e) b = degree (_root_.Surface.core e) c := by
      rw [h, map_add, map_zsmul, hd0, smul_zero, add_zero]
    rw [hdeg]
    exact eq_add_neg_iff_add_eq.2 h.symm

/-- **A bounding pair map in a boundary frame.**  A surface of type `(k + 2, 1, 0)` has at every
boundary point a boundary frame and an element of the Torelli group which acts in it as the
bounding pair map of the last two handles. -/
theorem exists_torelli_markedAction_eq_bpMap {k : ℕ} (hS : IsOfType S (k + 2) 1 0)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ (γ : C(Circle, S)) (hγ : γ 1 = x₀) (E : FundamentalGroup S x₀ ≃* HandleFree (k + 2))
      (φ : torelliGroup o),
      Injective γ ∧ range γ = (𝓡∂ 2).boundary S ∧
      E (fromPath (Path.Homotopic.Quotient.mk ((circleLoop γ).cast hγ.symm hγ.symm))) =
        surfaceRelator (k + 2) ∧
      markedAction hx₀ E (φ : Mod o (∅ : Set S)) =
        ((bpMap k (k + 1) (Nat.lt_succ_self (k + 1)) :
          _root_.Surface.Johnson.wordStabilizer (k + 2)) : MulAut (HandleFree (k + 2))) := by
  obtain ⟨c, hc1, μ, hci, hrange, hμ⟩ := hS.exists_boundaryFrame hx₀
  subst hc1
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  have hcb : ∀ z, c z ∈ (𝓡∂ 2).boundary S := fun z => hrange ▸ mem_range_self z
  obtain ⟨e, C, D, he, hdisj, hC, hD, hcov, hcap, hCt, hDt, hpC, hpD, hrim⟩ :=
    StableMappingClass.exists_pair_sides o hS
  simp only [forall_and] at he
  obtain ⟨hemb, hsm, hor, hside, hopen⟩ := he
  have hside' : ∀ i p, ((e i p ∈ C ↔ (p.2 : ℝ) ≤ 1 / 2) ∧ (e i p ∈ D ↔ 1 / 2 ≤ (p.2 : ℝ))) :=
    fun i p => ⟨hside.1 i p, hside.2 i p⟩
  have hbij := fun i p =>
    _root_.Surface.AnnulusExtension.bijective_mfderiv_of_preserves (hor i) p
  let eC : Bool → C(Circle × Icc (0 : ℝ) 1, S) := fun i => ⟨e i, (hsm i).continuous⟩
  let γ : Bool → C(Circle, S) := fun i => ⟨fun z => e i (z, ⟨1 / 2, by norm_num, by norm_num⟩),
    (hsm i).continuous.comp (by fun_prop)⟩
  have hcore : ∀ i, _root_.Surface.core (eC i) = γ i := fun i => rfl
  have hγC : ∀ i z, γ i z ∈ C ∧ γ i z ∈ D := fun i z =>
    ⟨(hside' i _).1.2 le_rfl, (hside' i _).2.2 le_rfl⟩
  have hcC : ∀ z, c z ∉ C := fun z => hrim _ (hcb z)
  have hcD : c 1 ∈ D := ((eq_univ_iff_forall.1 hcov) _).resolve_left (hcC 1)
  obtain ⟨E, i, P, ε, δ, hEc, hPD, hEu, ⟨pB, hEB⟩, ⟨pQ, hEQ⟩, hEC, hEβ, y, hy, hEy⟩ :=
    StableMappingClass.exists_mulEquiv_pair hemb hopen hside' hdisj hC hD hcov hcap hCt hDt hpC c
      hci hcC (fun x hx => hpD x (hx.imp id fun ⟨z, hz⟩ => hz ▸ hcb z)) γ (fun _ _ => rfl) μ hμ
      (x := ⟨c 1, hcD⟩) rfl
  refine ⟨c, rfl, E, ?_⟩
  -- the two cores separate together and neither alone
  let M : Set (Circle × Icc (0 : ℝ) 1) := {p | (p.2 : ℝ) = 1 / 2}
  have hγrange : ∀ j, range (γ j) = e j '' M := fun j => by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, congrArg (e j) (Prod.ext rfl (Subtype.ext hp.symm))⟩
  let yi : FundamentalGroup S (c 1) :=
    (fundamentalGroupMulEquivOfPath P).symm (circleClass (γ i))
  have hyi : RepresentsLoop yi (γ i) := ⟨P, MulEquiv.apply_symm_apply _ _⟩
  have hiso : ¬ _root_.Surface.IsotopicWithCompactSupport (e (!i) '' M) (e i '' M) := by
    obtain ⟨Ψ, hΨB, hΨQ⟩ := exists_hom_pairWord_ne_one k
    have hinj : ∀ j, Injective (γ j) := fun j z z' h => congrArg Prod.fst ((hemb j).injective h)
    rw [← hγrange, ← hγrange]
    refine StableMappingClass.not_isotopicWithCompactSupport_of_hom (Ψ.comp E.toMonoidHom)
      (hinj _) (hinj _) hy hyi ?_ ?_
    · simp [hEy, hΨB]
    · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [yi, hEβ, hΨQ]
  have hpair : _root_.Surface.IsBoundingPair (e (!i) '' M) (e i '' M) := by
    have h := StableMappingClass.isBoundingPair_of_sides hemb hopen hside' hdisj hC hD hcov hcap
      (isPreconnected_iff_preconnectedSpace.2 hCt.connectedSpace.toPreconnectedSpace)
      (isPreconnected_iff_preconnectedSpace.2 hDt.connectedSpace.toPreconnectedSpace) (!i)
      (by rwa [Bool.not_not])
    rwa [Bool.not_not] at h
  obtain ⟨-, -, -, hnb, hni, hcard, -⟩ := hpair
  have hdj : ∀ j, Disjoint (range (e j)) (range (e !j)) := by
    rintro (_ | _)
    exacts [hdisj, hdisj.symm]
  -- the twists and the dual maps
  have htw := fun j => _root_.Surface.AnnulusExtension.exists_twist o (hemb j).injective (hsm j)
    (hbij j) (disjoint_empty (range (e j)))
  choose f hfe hfo using htw
  choose d hd hdo using fun j => _root_.Surface.exists_dualMap (hemb j) (hsm j) (hbij j)
  obtain ⟨η, hη⟩ : ∃ η : ℤˣ, cls (d !i) = (η : ℤ) • cls (d i) := by
    rcases StableMappingClass.exists_cls_eq_or_neg (hemb i) (hsm i) (hbij i) (hemb !i) (hsm !i)
        (hbij !i) (hdj i) hni.isPreconnected hnb.isPreconnected
        (by rw [union_comm]; exact not_isPreconnected_of_card_eq_two hcard)
        (hd i) (hdo i) (hd !i) (hdo !i) with h | h
    · exact ⟨1, by rw [h, Units.val_one, one_smul]⟩
    · exact ⟨-1, by rw [h, Units.val_neg, Units.val_one, neg_one_smul]⟩
  let σ : ℤˣ := -(ε * δ * η)
  let G : diffeoGroup o (∅ : Set S) := f (!i) ^ (σ : ℤ) * f i
  -- no winding is changed
  have hwind : ∀ b, pullback ((G : S ≃ₜ S) : C(S, S)) b = b := by
    intro b
    let W : HandleFree (k + 2) →* Multiplicative ℤ :=
      MonoidHom.mk' (fun w => Multiplicative.ofAdd (winding b (E.symm w))) fun w w' => by
        rw [← ofAdd_add, map_mul, winding, map_mul, ofMul_mul, map_add]
    have hW : W (pairWord k) = W (lastHandles k 2 (FreeGroup.of (Sum.inr 1))) := by
      simp only [pairWord, map_mul, map_inv]
      rw [mul_inv_cancel_comm, mul_inv_cancel, one_mul, mul_inv_cancel_comm]
    set wB := (W (lastHandles k 2 (FreeGroup.of (Sum.inr 1)))).toAdd
    have hdeg : ∀ {z : FundamentalGroup S (c 1)} {α : C(Circle, S)}, RepresentsLoop z α →
        degree α b = (W (E z)).toAdd := fun {z α} hz => by
      rw [← winding_eq_degree hz b]
      show _ = winding b (E.symm (E z))
      rw [E.symm_apply_apply]
    have hi : degree (γ i) b = (ε : ℤ) * wB := by
      rw [hdeg hyi, hEβ, map_zpow, toAdd_zpow, hW, smul_eq_mul]
    have hni' : degree (γ !i) b = (δ : ℤ) * wB := by
      rw [hdeg hy, hEy, map_zpow, toAdd_zpow, smul_eq_mul]
    have h0 : degree (γ i) (cls (d !i)) = 0 := by
      rw [degree_cls, show (d !i).comp (γ i) = ContinuousMap.const Circle 1 from
        ContinuousMap.ext fun z => hdo (!i) _ (disjoint_left.1 (hdj i) ⟨_, rfl⟩),
        Circle.degree_const]
    rw [show ((G : S ≃ₜ S) : C(S, S)) =
        (((f (!i) ^ (σ : ℤ) : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S)).comp
          ((f i : S ≃ₜ S) : C(S, S)) from rfl, pullback_comp,
      pullback_twist_zpow o (e := eC !i) (hemb !i) (hsm !i) (hbij !i) (hfe !i) (hfo !i) (hd !i)
        (hdo !i) σ b]
    have h1 := pullback_twist_zpow o (e := eC i) (hemb i) (hsm i) (hbij i) (hfe i) (hfo i) (hd i)
      (hdo i) 1
    rw [Units.val_one, zpow_one] at h1
    rw [h1, hcore, hcore, map_add, map_zsmul, h0, smul_zero, add_zero, one_mul, hni', hi, hη,
      smul_smul, add_assoc, ← add_zsmul]
    have hz : (σ : ℤ) * ((δ : ℤ) * wB) * (η : ℤ) + (ε : ℤ) * wB = 0 := by
      have hδ : (δ : ℤ) * δ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      have hη' : (η : ℤ) * η = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      simp only [σ, Units.val_neg, Units.val_mul]
      linear_combination (-(ε : ℤ) * wB * ((η : ℤ) * η)) * hδ + (-(ε : ℤ) * wB) * hη'
    rw [hz, zero_zsmul, add_zero]
  have hexpo : ∀ a, _root_.Surface.Johnson.expo
      (E (mapOfEq ((G : S ≃ₜ S) : C(S, S)) (G.2.1.2 _ hx₀) a)) =
        _root_.Surface.Johnson.expo (E a) := fun a =>
    expo_eq_of_forall_winding hS E fun b => by rw [winding_mapOfEq, hwind]
  have hTor : (QuotientGroup.mk G : Mod o (∅ : Set S)) ∈ torelliGroup o :=
    mk_mem_torelliGroup_of_forall_expo hx₀ E G hexpo
  -- the action on the loops
  have hopen' : ∀ j, IsClosed (Subtype.val ⁻¹'
      (e j '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / 2})ᶜ : Set ↥C) := by
    intro j
    have : (Subtype.val ⁻¹' (e j '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / 2})ᶜ : Set ↥C) =
        Subtype.val ⁻¹' (e j '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})ᶜ := by
      ext x
      refine not_congr ⟨?_, ?_⟩
      · exact fun ⟨p, hp, hpx⟩ => ⟨p, ⟨hp.1, by linarith [hp.2]⟩, hpx⟩
      · exact fun ⟨p, hp, hpx⟩ => ⟨p, ⟨hp.1, (hside' j p).1.1 (hpx ▸ x.2)⟩, hpx⟩
    rw [this]
    exact (hopen j).isClosed_compl.preimage continuous_subtype_val
  choose f' hf' hfix hconj hoff using fun j => StableMappingClass.exists_twist_rep_lower (o := o)
    (hemb j).injective (hsm j) (hbij j) (disjoint_empty _) (hfe j) (hfo j) (A := C) (B := D)
    (fun p hp => (hside' j p).1.2 hp) (fun p hp => (hside' j p).2.1 hp) (hopen' j) (γ j)
    fun z => rfl
  let A : Bool → MulAut (HandleFree (k + 2)) := fun j =>
    markedAction hx₀ E (QuotientGroup.mk (f' j) : Mod o (∅ : Set S))
  let iD : FundamentalGroup ↥D (⟨c 1, hcD⟩ : ↥D) →* FundamentalGroup S (c 1) :=
    mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ rfl
  have hA : ∀ j z, A j (E z) =
      E (mapOfEq ((f' j : S ≃ₜ S) : C(S, S)) ((f' j).2.1.2 _ hx₀) z) := fun j z =>
    StableMappingClass.markedAction_mk_apply _ _ _ _
  have hAD : ∀ j p, A j (E (iD p)) = E (iD p) := fun j p => by
    rw [hA]
    exact congrArg E (StableMappingClass.mapOfEq_subtype_eq_self rfl _ _ (hfix j) p)
  let β : MulAut (HandleFree (k + 2)) := markedAction hx₀ E (QuotientGroup.mk G : Mod o (∅ : Set S))
  have hβ : ∀ z, β z = (A (!i) ^ (σ : ℤ)) (A i z) := fun z => by
    simp only [β, G, A, hf', QuotientGroup.mk_mul, QuotientGroup.mk_zpow, map_mul, map_zpow]
    rfl
  have hβD : ∀ p, β (E (iD p)) = E (iD p) := fun p => by
    rw [hβ, hAD, zpow_apply_eq_self _ _ (hAD (!i) p)]
  have hlow : ∀ u, β (firstHandles k 2 u) = firstHandles k 2 u := fun u => by
    obtain ⟨p, hp⟩ := hEu u
    rw [← hp, hβD]
  have hconjC : ∀ j, β (lastHandles k 2 (FreeGroup.of (Sum.map (fun _ => 0) (fun _ => 0) j))) =
      pairWord k ^ (ε : ℤ) *
          lastHandles k 2 (FreeGroup.of (Sum.map (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) j)) *
        (pairWord k ^ (ε : ℤ))⁻¹ := by
    intro j
    obtain ⟨b, hb, p, hp⟩ := hEC j
    have hfixγ : ∀ j', (f' j' : S ≃ₜ S) (γ i 1) = γ i 1 := fun j' => hfix j' _ (hγC i 1).2
    have hAP : ∀ j' (z : FundamentalGroup S (γ i 1)),
        A j' (E ((fundamentalGroupMulEquivOfPath P).symm z)) =
          E ((fundamentalGroupMulEquivOfPath P).symm
            (mapOfEq ((f' j' : S ≃ₜ S) : C(S, S)) (hfixγ j') z)) := fun j' z => by
      rw [hA]
      refine congrArg E ((MulEquiv.eq_symm_apply _).2 ?_)
      rw [← StableMappingClass.mapOfEq_mulEquivOfPath_self _ ((f' j').2.1.2 _ hx₀) (hfixγ j') P
        fun t => hfix j' _ (hPD t), MulEquiv.apply_symm_apply]
    have hnot : γ i 1 ∉ e (!i) '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / 2} := by
      rintro ⟨q, -, hq⟩
      exact disjoint_left.1 (hdj i) ⟨_, rfl⟩ ⟨q, hq⟩
    have hself : A (!i) (lastHandles k 2 (FreeGroup.of (Sum.map (fun _ : Fin 1 => 0)
        (fun _ : Fin 1 => 0) j))) =
        lastHandles k 2 (FreeGroup.of (Sum.map (fun _ => 0) (fun _ => 0) j)) := by
      rw [← hp, hAP, hoff (!i) b _ hb _ hnot p]
    have hQ : A (!i) (pairWord k) = pairWord k := by rw [← hEQ]; exact hAD _ _
    have hAi : A i (lastHandles k 2 (FreeGroup.of (Sum.map (fun _ : Fin 1 => 0)
        (fun _ : Fin 1 => 0) j))) = pairWord k ^ (ε : ℤ) *
          lastHandles k 2 (FreeGroup.of (Sum.map (fun _ => 0) (fun _ => 0) j)) *
          (pairWord k ^ (ε : ℤ))⁻¹ := by
      conv_lhs => rw [← hp, hAP, hconj i b hb]
      simp only [map_mul, map_inv]
      rw [hEβ, hp]
    rw [hβ, hAi]
    apply zpow_apply_eq_self
    rw [map_mul, map_mul, map_inv, map_zpow, hQ, hself]
  obtain ⟨ea, eb⟩ := StableMappingClass.lastHandles_of k 0
  obtain ⟨-, eB⟩ := StableMappingClass.lastHandles_of k 1
  simp only [Fin.val_zero, add_zero, Fin.val_one] at ea eb eB
  have hstd : β = ((bpMap k (k + 1) (Nat.lt_succ_self (k + 1)) ^ (ε : ℤ) :
      _root_.Surface.Johnson.wordStabilizer (k + 2)) : MulAut (HandleFree (k + 2))) :=
    StableMappingClass.eq_bpMap_zpow β ε
    (fun j hj => by
      obtain ⟨e₁, e₂⟩ := StableMappingClass.firstHandles_of k ⟨j, hj⟩
      rw [← e₁, ← e₂, hlow, hlow]
      exact ⟨rfl, rfl⟩)
    (by rw [← eB, ← hEB, hβD])
    (by rw [← StableMappingClass.pairWord_eq_pivotWord, ← hEQ, hβD])
    (fun x hx => by
      rcases List.mem_pair.1 hx with rfl | rfl
      · have := hconjC (Sum.inl 0)
        rwa [Sum.map_inl, ea, StableMappingClass.pairWord_eq_pivotWord] at this
      · have := hconjC (Sum.inr 0)
        rwa [Sum.map_inr, eb, StableMappingClass.pairWord_eq_pivotWord] at this)
    (by
      obtain ⟨a, ha⟩ := E.surjective (handleA (k + 2) (k + 1))
      rw [← ha]
      exact (congrArg _ (StableMappingClass.markedAction_mk_apply _ _ G a)).trans (hexpo a))
  refine ⟨(⟨QuotientGroup.mk G, hTor⟩ : torelliGroup o) ^ (ε : ℤ), hci, hrange, hEc, ?_⟩
  rw [Subgroup.coe_zpow, map_zpow]
  show β ^ (ε : ℤ) = _
  rw [hstd, ← Subgroup.coe_zpow, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    zpow_one]

end FurtherTheory.Johnson
