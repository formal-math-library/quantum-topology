/-
Two bends of one side are completed to a square.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.BendNode
import Canon.Bridge.Proofs.Heegaard.Stable.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.Transport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.Slides
import Canon.Lemmas.FurtherProofs.FloerNaturality.SimpleLoops.Proofs.SimpleLoops
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HandleCalculus.GoodSide.Surgery

/-!
# Squares of bends

Let a functor of steps be natural, and let disjoint bends commute. Two bends of one side off a set
which meets its boundary in the basepoint are completed to a square, which commutes up to a
diffeomorphism at rest near the set: the ball of the second bend is slid off that of the first one.

## Main definitions

* `FurtherProofs.FloerNaturality.BendsCommute`: disjoint bends commute.
* `FurtherProofs.FloerNaturality.AgreeOff`: isomorphisms that agree up to a diffeomorphism.

## Main results

* `FurtherProofs.FloerNaturality.exists_square`
-/

noncomputable section

open CategoryTheory Set Metric Filter Function FloerAnalysis
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open Canon Canon.BirthModel Bridge.Stable HandleCalculus FurtherTheory.FloerNaturality

variable {X : BasedThreeManifold} {K : Set X.carrier} {U V W U' V' W' : BasedSide X}
  {d e : BasedDiffeomorphism X X} {ψ χ : OpenPartialHomeomorph X.carrier Space}

/-! ### Sides -/

/-- The sides of a based manifold are flat. -/
theorem isFlatSide (U : BasedSide X) : IsFlatSide U.carrier := by
  obtain ⟨g, hg, hs⟩ := U.exists_isSplittingSet
  let M : ClosedOrientedManifold 3 := { carrier := X.carrier, orientation := X.orientation.toOther }
  obtain ⟨H, m, hm, -⟩ := IsSplittingSet.exists_middleSurface (M := M) hg hs
  exact (isFlatSide_lowSide ⟨H, m⟩).of_isFlowMovable hm.symm

/-- A bend off a point does not change a side near it. -/
theorem eventually_mem_iff_of_isBendIn {A B : Set X.carrier} (h : IsBendIn ψ A B) {x : X.carrier}
    (hx : x ∉ ψ.source) : ∀ᶠ y in 𝓝 x, (y ∈ B ↔ y ∈ A) := by
  have h1 : x ∉ ψ.symm '' closedBall 0 128 := fun ⟨y, hy, hyx⟩ =>
    hx (hyx ▸ ψ.map_target (h.closedBall_subset hy))
  filter_upwards [(isClosed_symm_image_closedBall h.closedBall_subset).isOpen_compl.mem_nhds h1]
    with y hy
  exact mem_iff_of_notMem_core h.mem_iff h.mem_iff_of_notMem fun hys => not_lt.1 fun hlt =>
    hy ⟨ψ y, mem_closedBall_zero_iff.2 (hlt.le.trans (by norm_num)), ψ.left_inv hys⟩

/-- Being a point of the frontier depends on the set near the point only. -/
theorem mem_frontier_iff_of_eventually {M : Type*} [TopologicalSpace M] {A B : Set M} {x : M}
    (h : ∀ᶠ y in 𝓝 x, (y ∈ A ↔ y ∈ B)) : x ∈ frontier A ↔ x ∈ frontier B := by
  simp only [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently,
    mem_compl_iff]
  exact and_congr (frequently_congr h) (frequently_congr (h.mono fun _ hy => not_congr hy))

/-- Lower sides of splittings pull back along diffeomorphisms. -/
private theorem isSplittingSet_comp {f : X.carrier → ℝ} {A : Set X.carrier}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (h : IsSplittingSet f A)
    (ψ : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier) : IsSplittingSet (f ∘ ψ) (ψ ⁻¹' A) := by
  obtain ⟨Y, k, hs, rfl⟩ := h
  have hrate : ∀ {G : X.carrier → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G → ∀ y,
      differential (𝓡 3) 𝓘(ℝ, ℝ) (G ∘ ψ) y (fieldImage ψ.symm Y y) =
        differential (𝓡 3) 𝓘(ℝ, ℝ) G (ψ y) (Y (ψ y)) := fun {G} hG y => by
    have e : differential (𝓡 3) 𝓘(ℝ, ℝ) ((G ∘ ψ) ∘ ψ.symm) (ψ y) =
        (differential (𝓡 3) 𝓘(ℝ, ℝ) (G ∘ ψ) (ψ.symm (ψ y))).comp
          (differential (𝓡 3) (𝓡 3) ψ.symm (ψ y)) :=
      differential_comp ((hG.comp ψ.contMDiff).mdifferentiable (by simp) _)
        (ψ.symm.mdifferentiable (by simp) _)
    rw [show (G ∘ ψ) ∘ ψ.symm = G from funext fun x => by simp, ψ.symm_apply_apply] at e
    rw [e]
    rfl
  refine ⟨fieldImage ψ.symm Y, k ∘ ψ, ⟨⟨contMDiff_fieldImage _ hs.pseudoGradient.contMDiff_field,
    fun p hp => ?_, fun p hp => ?_⟩, ⟨hs.cut.contMDiff.comp ψ.contMDiff, fun p hp => ?_⟩,
    fun p hp => ?_⟩, rfl⟩
  · show differential (𝓡 3) (𝓡 3) ψ.symm (ψ p) (Y (ψ p)) = 0
    rw [hs.pseudoGradient.eq_zero _ ((isCriticalPoint_comp_diffeomorph_iff ψ).1 hp), map_zero]
  · rw [hrate hf]
    exact hs.pseudoGradient.pos _ fun hc => hp ((isCriticalPoint_comp_diffeomorph_iff ψ).2 hc)
  · rw [hrate hs.cut.contMDiff]
    exact hs.cut.pos _ hp
  · exact (hs.neg_iff _ ((isCriticalPoint_comp_diffeomorph_iff ψ).1 hp)).trans
      (isLowCritical_comp_iff' (ψ.isLocalDiffeomorph p) hf).symm

/-- A bend of a side off the basepoint is a side. -/
theorem exists_basedSide_of_isBendIn {A : Set X.carrier} (h : IsBendIn ψ U.carrier A)
    (hw : X.basepoint ∉ ψ.source) : ∃ V : BasedSide X, V.carrier = A := by
  obtain ⟨g, hg, hs⟩ := U.exists_isSplittingSet
  let M : ClosedOrientedManifold 3 := { carrier := X.carrier, orientation := X.orientation.toOther }
  obtain ⟨G, B, hG, hB, hAB, -⟩ := IsBend.exists_isSplittingSet (M := M) hg hs (isFlatSide U)
    ⟨ψ, h.mem_maximalAtlas, h.closedBall_subset, h.mem_iff, h.mem_iff_of_notMem⟩
  obtain ⟨e, -, rfl, -, -⟩ := exists_isIsotopyEnd_of_isFlowMovable hAB
  have he : Injective e := e.injective
  have h1 := isSplittingSet_comp hG.1 hB e
  rw [preimage_image_eq A he] at h1
  exact ⟨⟨A, ⟨G ∘ e, isMorseFunction_comp_symm e.symm hG, h1⟩, (mem_frontier_iff_of_eventually
    (eventually_mem_iff_of_isBendIn h hw)).2 U.mem_frontier⟩, rfl⟩

/-- In the chart of a bend the boundary of the side has a point outside the ball. -/
theorem exists_mem_frontier_notMem_ball {A B : Set X.carrier} (h : IsBendIn ψ A B) :
    ∃ x ∈ ψ.source, x ∈ frontier A ∧ x ∉ ψ.symm '' closedBall 0 128 := by
  obtain ⟨s, hs, hst⟩ := exists_closedBall_subset_target h.closedBall_subset (by norm_num)
  set a : ℝ := √(s ^ 2 / 2)
  set y : Space := !₂[0, a, a]
  have hy : ‖y‖ = s := by
    have ha : a ^ 2 = s ^ 2 / 2 := Real.sq_sqrt (by positivity)
    rw [← pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero]
    simp [y, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ha]
  have hyt : y ∈ ψ.target := hst (mem_closedBall_zero_iff.2 hy.le)
  refine ⟨ψ.symm y, ψ.map_target hyt, (mem_frontier_iff_flat h.mem_maximalAtlas
    (fun x hx => (h.mem_iff x hx).1) (ψ.map_target hyt)).2 (by
      rw [ψ.right_inv hyt]; simp [flat, y]), fun ⟨z, hz, hzy⟩ => ?_⟩
  rw [ψ.symm.injOn (h.closedBall_subset hz) hyt hzy, mem_closedBall_zero_iff, hy] at hz
  linarith

/-! ### Isomorphisms that agree up to a diffeomorphism -/

variable {C : Type u} [Category.{v} C] {S : SideFunctor X C}

/-- A slide acts trivially. -/
theorem IsSlide.carry_eq (h : IsSlide K U.carrier d) (hn : S.IsNatural) (hd : d.IsIsotopicToId)
    (hU : d.toDiffeomorph '' U.carrier = U.carrier) : S.carry d hd hU = Iso.refl (S.obj U) := by
  obtain ⟨Ψ, hΨ, h0, rfl, hK⟩ := h
  exact hn.carry_of_keep hΨ h0 (fun t => (hK t).1) hd

/-- The identity acts trivially. -/
theorem carry_eq_refl (hn : S.IsNatural) (hd : d.IsIsotopicToId)
    (hU : d.toDiffeomorph '' U.carrier = U.carrier) (h : ∀ x, d x = x) :
    S.carry d hd hU = Iso.refl (S.obj U) :=
  hn.carry_of_keep (Ψ := fun _ => d) (d.toDiffeomorph.contMDiff.comp contMDiff_snd) h
    (fun _ => hU) hd

/-- The second isomorphism is the first one followed by a diffeomorphism at rest near `K`. -/
def AgreeOff (K : Set X.carrier) (φ : S.obj U ≅ S.obj V) (φ' : S.obj U ≅ S.obj V') : Prop :=
  ∃ (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' V.carrier = V'.carrier),
    (∀ x ∈ K, ∀ᶠ y in 𝓝 x, d y = y) ∧ φ ≪≫ S.carry d hd h = φ'

variable {φ : S.obj U ≅ S.obj V} {φ' : S.obj U ≅ S.obj V'}

theorem AgreeOff.refl (hn : S.IsNatural) (φ : S.obj U ≅ S.obj V) : AgreeOff K φ φ := by
  have h : (BasedDiffeomorphism.id X).toDiffeomorph '' V.carrier = V.carrier := image_id _
  exact ⟨.id X, BasedDiffeomorphism.isIsotopicToId_id X, h, fun _ _ => .of_forall fun _ => rfl,
    by rw [carry_eq_refl hn _ h fun _ => rfl, Iso.trans_refl]⟩

/-- A diffeomorphism at rest near a set has an inverse at rest near it. -/
theorem eventually_inv_apply_eq {x : X.carrier} (h : ∀ᶠ y in 𝓝 x, d y = y) :
    ∀ᶠ y in 𝓝 x, d.inv y = y :=
  h.mono fun y hy => (congrArg d.inv hy).symm.trans (d.inv_apply_apply y)

/-- The inverse carries the image back. -/
theorem image_inv {A B : Set X.carrier} (h : d.toDiffeomorph '' A = B) :
    d.inv.toDiffeomorph '' B = A := by
  rw [← h]
  exact (image_image _ _ _).trans ((image_congr fun x _ => d.inv_apply_apply x).trans (image_id' A))

/-- A diffeomorphism and its inverse cancel. -/
theorem carry_trans_carry_inv (hn : S.IsNatural) (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' V.carrier = V'.carrier) :
    S.carry d hd h ≪≫ S.carry d.inv (isIsotopicToId_inv hd) (image_inv h) = Iso.refl (S.obj V) := by
  have h1 : ((BasedDiffeomorphism.id X).toDiffeomorph '' V.carrier) = V.carrier := image_id _
  rw [S.carry_trans d d.inv (.id X) hd _ (BasedDiffeomorphism.isIsotopicToId_id X) h _
    (fun x => (d.inv_apply_apply x).symm) h1, carry_eq_refl hn _ _ fun _ => rfl]

theorem AgreeOff.symm (h : AgreeOff K φ φ') (hn : S.IsNatural) : AgreeOff K φ' φ := by
  obtain ⟨d, hd, hV, hK, rfl⟩ := h
  exact ⟨d.inv, isIsotopicToId_inv hd, image_inv hV, fun x hx => eventually_inv_apply_eq (hK x hx),
    by rw [Iso.trans_assoc, carry_trans_carry_inv hn, Iso.trans_refl]⟩

theorem AgreeOff.trans {φ'' : S.obj U ≅ S.obj W} (h : AgreeOff K φ φ') (h' : AgreeOff K φ' φ'') :
    AgreeOff K φ φ'' := by
  obtain ⟨d, hd, hV, hK, rfl⟩ := h
  obtain ⟨e, he, hV', hK', rfl⟩ := h'
  have h1 : (e.comp d).toDiffeomorph '' V.carrier = W.carrier :=
    (image_comp e d V.carrier).trans ((congrArg _ hV).trans hV')
  refine ⟨e.comp d, isIsotopicToId_comp hd he, h1, fun x hx => ?_, ?_⟩
  · filter_upwards [hK x hx, hK' x hx] with y hy hy'
    rw [BasedDiffeomorphism.comp_apply, hy, hy']
  · rw [Iso.trans_assoc, S.carry_trans d e (e.comp d) hd he _ hV hV' (fun _ => rfl)]

theorem AgreeOff.trans_left (h : AgreeOff K φ φ') (χ : S.obj W ≅ S.obj U) :
    AgreeOff K (χ ≪≫ φ) (χ ≪≫ φ') := by
  obtain ⟨d, hd, hV, hK, rfl⟩ := h
  exact ⟨d, hd, hV, hK, Iso.trans_assoc _ _ _⟩

/-! ### Bends -/

/-- The chart after a diffeomorphism. -/
def movedChart (d : BasedDiffeomorphism X X) (ψ : OpenPartialHomeomorph X.carrier Space) :
    OpenPartialHomeomorph X.carrier Space :=
  d.inv.toDiffeomorph.toHomeomorph.transOpenPartialHomeomorph ψ

theorem mem_movedChart_source {x : X.carrier} :
    x ∈ (movedChart d ψ).source ↔ d.inv x ∈ ψ.source := Iff.rfl

theorem movedChart_symm_apply (y : Space) : (movedChart d ψ).symm y = d (ψ.symm y) := rfl

/-- The inverse of a diffeomorphism acts as the inverse. -/
theorem carry_inv (hn : S.IsNatural) (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' V.carrier = V'.carrier) :
    S.carry d.inv (isIsotopicToId_inv hd) (image_inv h) = (S.carry d hd h).symm := by
  rw [← Iso.refl_trans (S.carry d.inv _ _), ← Iso.symm_self_id (S.carry d hd h), Iso.trans_assoc,
    carry_trans_carry_inv hn, Iso.trans_refl]

/-- A bend is carried along by a diffeomorphism. -/
theorem exists_isBend_movedChart (hn : S.IsNatural) {β : S.obj V ≅ S.obj W}
    (hψ : IsBendIn ψ V.carrier W.carrier) (hw : X.basepoint ∉ ψ.source) (hβ : S.IsBend ψ β)
    (hd : d.IsIsotopicToId) (hV : d.toDiffeomorph '' V.carrier = V'.carrier)
    (hW : d.toDiffeomorph '' W.carrier = W'.carrier) :
    ∃ β' : S.obj V' ≅ S.obj W', IsBendIn (movedChart d ψ) V'.carrier W'.carrier ∧
      S.IsBend (movedChart d ψ) β' ∧ β ≪≫ S.carry d hd hW = S.carry d hd hV ≪≫ β' := by
  refine ⟨_, isBendIn_trans hψ d.inv (image_inv hV) (image_inv hW), hn.isBend_carry hψ hw hβ d.inv
    (isIsotopicToId_inv hd) (image_inv hV) (image_inv hW), ?_⟩
  rw [carry_inv hn hd hV, carry_inv hn hd hW, Iso.symm_symm_eq, ← Iso.trans_assoc,
    Iso.self_symm_id, Iso.refl_trans]

/-- Diffeomorphisms at rest near a set keep charts off it. -/
theorem disjoint_movedChart (hd : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, d y = y) (h : Disjoint ψ.source K) :
    Disjoint (movedChart d ψ).source K := disjoint_left.2 fun x hx hxK => by
  rw [mem_movedChart_source, (eventually_inv_apply_eq (hd x hxK)).self_of_nhds] at hx
  exact disjoint_left.1 h hx hxK

/-- Two bends of a set in disjoint charts at once. -/
theorem exists_isBendIn_both {A B B' : Set X.carrier} (h : IsBendIn ψ A B) (h' : IsBendIn χ A B')
    (hd : Disjoint ψ.source χ.source) : ∃ D, IsBendIn χ B D ∧ IsBendIn ψ B' D := by
  classical
  set D : Set X.carrier := {x | (x ∈ ψ.source ∧ x ∈ B) ∨ (x ∉ ψ.source ∧ x ∈ B')}
  have hD : ∀ x ∈ ψ.source, (x ∈ D ↔ x ∈ B) := fun x hx => by simp [D, hx]
  have hD' : ∀ x ∉ ψ.source, (x ∈ D ↔ x ∈ B') := fun x hx => by simp [D, hx]
  refine ⟨D, ⟨h'.mem_maximalAtlas, h'.closedBall_subset, fun x hx => ?_, fun x hx => ?_⟩,
    h.mem_maximalAtlas, h.closedBall_subset, fun x hx => ?_, hD'⟩
  · have hn : x ∉ ψ.source := fun h => disjoint_left.1 hd h hx
    exact ⟨(h.mem_iff_of_notMem x hn).trans (h'.mem_iff x hx).1,
      (hD' x hn).trans (h'.mem_iff x hx).2⟩
  · by_cases hn : x ∈ ψ.source
    · exact hD x hn
    · exact (hD' x hn).trans ((h'.mem_iff_of_notMem x hx).trans (h.mem_iff_of_notMem x hn).symm)
  · exact ⟨(h'.mem_iff_of_notMem x (disjoint_left.1 hd hx)).trans (h.mem_iff x hx).1,
      (hD x hx).trans (h.mem_iff x hx).2⟩

/-- A chart can be cut down to an open set about the ball of a bend. -/
theorem isBendIn_restr {A B : Set X.carrier} (h : IsBendIn ψ A B) {O : Set X.carrier}
    (hO : IsOpen O) (hball : ψ.symm '' closedBall 0 128 ⊆ O) : IsBendIn (ψ.restr O) A B :=
  h.restr fun y hy => by
    have h1 := (ψ.restr O).map_source (x := ψ.symm y)
      ⟨ψ.map_target (h.closedBall_subset hy), hO.interior_eq.symm ▸ hball ⟨y, hy, rfl⟩⟩
    rwa [show ψ.restr O (ψ.symm y) = y from ψ.right_inv (h.closedBall_subset hy)] at h1

variable (S) in
/-- **Disjoint bends commute.** -/
def BendsCommute : Prop :=
  ∀ ⦃U V V' W : BasedSide X⦄ ⦃ψ ψ' : OpenPartialHomeomorph X.carrier Space⦄,
    X.basepoint ∉ ψ.source → X.basepoint ∉ ψ'.source → Disjoint ψ.source ψ'.source →
    IsBendIn ψ U.carrier V.carrier → IsBendIn ψ' U.carrier V'.carrier →
    IsBendIn ψ' V.carrier W.carrier → IsBendIn ψ V'.carrier W.carrier →
    ∀ ⦃β : S.obj U ≅ S.obj V⦄ ⦃β' : S.obj U ≅ S.obj V'⦄ ⦃γ : S.obj V ≅ S.obj W⦄
      ⦃γ' : S.obj V' ≅ S.obj W⦄, S.IsBend ψ β → S.IsBend ψ' β' → S.IsBend ψ' γ → S.IsBend ψ γ' →
        β ≪≫ γ = β' ≪≫ γ'

/-- The isomorphism is that of a bend in a chart off `K`. -/
def IsBendIso (K : Set X.carrier) (β : S.obj U ≅ S.obj V) : Prop :=
  ∃ ψ, IsBendIn ψ U.carrier V.carrier ∧ Disjoint ψ.source K ∧ S.IsBend ψ β

/-- **Two bends of one side are completed to a square.** -/
theorem exists_square (hn : S.IsNatural) (hc : BendsCommute S) (hK : IsClosed K)
    (hw : X.basepoint ∈ K) (hV : frontier V.carrier ∩ K ⊆ {X.basepoint}) {β : S.obj V ≅ S.obj W}
    {γ : S.obj V ≅ S.obj W'} (hβ : IsBendIso K β) (hγ : IsBendIso K γ) :
    ∃ (Q Q' : BasedSide X) (γ' : S.obj W ≅ S.obj Q) (β' : S.obj W' ≅ S.obj Q'),
      IsBendIso K γ' ∧ IsBendIso K β' ∧ AgreeOff K (β ≪≫ γ') (γ ≪≫ β') := by
  obtain ⟨ψ, hψ, hψK, hβ⟩ := hβ
  obtain ⟨χ, hχ, hχK, hγ⟩ := hγ
  have hψw := disjoint_right.1 hψK hw
  have hχw := disjoint_right.1 hχK hw
  have hB := isClosed_symm_image_closedBall hψ.closedBall_subset
  -- the second ball slid off the first one
  obtain ⟨q, hqψ, hq, hqB⟩ := exists_mem_frontier_notMem_ball hψ
  obtain ⟨d, hd, hdB⟩ := exists_isSlide_ball hK hw (isFlatSide V) ((finite_singleton _).subset hV)
    hχ.mem_maximalAtlas hχK (by norm_num : (0 : ℝ) ≤ 128) hχ.closedBall_subset
    (fun x hx => (hχ.mem_iff x hx).1) hB.isOpen_compl ⟨hq, disjoint_left.1 hψK hqψ⟩ hqB
  have hdi := hd.isIsotopicToId
  have hW' : d.toDiffeomorph '' W'.carrier = (W'.image d).carrier := rfl
  obtain ⟨γ₁, hχ₁, hγ₁, e₁⟩ := exists_isBend_movedChart hn hχ hχw hγ hdi hd.image_eq hW'
  rw [hd.carry_eq hn, Iso.refl_trans] at e₁
  set χ₁ := movedChart d χ
  have hχ₁K : Disjoint χ₁.source K := disjoint_movedChart hd.eventually_eq hχK
  obtain ⟨O, O', hO, hO', hψO, hχO, hOO⟩ := SeparatedNhds.of_isCompact_isCompact hB.isCompact
    (isClosed_symm_image_closedBall hχ₁.closedBall_subset).isCompact (disjoint_right.2 (by
      rintro _ ⟨y, hy, rfl⟩
      exact hdB ⟨_, ⟨y, hy, rfl⟩, rfl⟩))
  have hψ' := isBendIn_restr hψ hO hψO
  have hχ' := isBendIn_restr hχ₁ hO' hχO
  have hdis : Disjoint (ψ.restr O).source (χ₁.restr O').source :=
    hOO.mono (fun x hx => interior_subset hx.2) fun x hx => interior_subset hx.2
  have hwψ' : X.basepoint ∉ (ψ.restr O).source := fun h => hψw h.1
  have hwχ' : X.basepoint ∉ (χ₁.restr O').source := fun h => disjoint_right.1 hχ₁K hw h.1
  -- both bends at once
  obtain ⟨D, hWD, hWD'⟩ := exists_isBendIn_both hψ' hχ' hdis
  obtain ⟨Q, rfl⟩ := exists_basedSide_of_isBendIn (U := W) hWD hwχ'
  obtain ⟨γ₂, hγ₂⟩ := S.exists_isBend hWD hwχ'
  obtain ⟨β₂, hβ₂⟩ := S.exists_isBend (U := W'.image d) hWD' hwψ'
  have hsq := hc hwψ' hwχ' hdis hψ' hχ' hWD hWD' (hn.isBend_restr hψ hψw hβ hO hψ')
    (hn.isBend_restr hχ₁ (disjoint_right.1 hχ₁K hw) hγ₁ hO' hχ') hγ₂ hβ₂
  -- the second bend carried back
  have hinv := isIsotopicToId_inv hdi
  have hd' : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, d.inv y = y := fun x hx =>
    eventually_inv_apply_eq (hd.eventually_eq x hx)
  have hQ : d.inv.toDiffeomorph '' Q.carrier = (Q.image d.inv).carrier := rfl
  obtain ⟨β', hβ', hβ'', e₂⟩ := exists_isBend_movedChart hn hWD' hwψ' hβ₂ hinv (image_inv hW') hQ
  refine ⟨Q, Q.image d.inv, γ₂, β', ⟨_, hWD, hχ₁K.mono_left fun x hx => hx.1, hγ₂⟩,
    ⟨_, hβ', disjoint_movedChart hd' (hψK.mono_left fun x hx => hx.1), hβ''⟩, d.inv, hinv, hQ, hd',
    ?_⟩
  rw [hsq, Iso.trans_assoc, e₂, ← Iso.trans_assoc, ← e₁, Iso.trans_assoc γ,
    carry_trans_carry_inv hn, Iso.trans_refl]

end FurtherProofs.FloerNaturality

end
