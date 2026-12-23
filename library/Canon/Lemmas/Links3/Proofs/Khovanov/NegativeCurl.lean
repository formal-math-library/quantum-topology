import Canon.Lemmas.Diagram.ResolveAt
import Canon.Lemmas.Links3.Proofs.Khovanov.CurlRelabelling
import Canon.Lemmas.Links3.Proofs.Khovanov.StandardMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.Curl

/-!
# The chain map of a negative curl

A negative curl is the mirror image of a positive one, and officially its isomorphism is the dual
one.  The chain map `ρ₁` of the proofs is dual to the official chain map of the mirror image up to
the sign `-1` to the number of negative crossings.  When this sign is `-1`, the crossing of the curl
is exchanged with the one before it in the official move, which changes the sign.

## Main results

* `Published3.Links.NegativeCurl.unitOnLoop_pairing`: the two chain maps are dual up to a sign.
* `Published3.Links.NegativeCurl.exists_isMove`: the official move with the chain map of the proofs.
-/

noncomputable section

namespace Published3.Links.NegativeCurl

open Canon.LinkHomology KhovanovB Diagram Diagram.PD IsotopyMap MarkedMoves
open Canon (LinkDiagram)
open Published3.Khovanov (IsMove)

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}

/-- The later crossings, when a crossing is added at the end. -/
theorem laterCount_lift (M : ReidemeisterOneData D D') (hs : (M.s : ℕ) % 2 = 0)
    (g : KhovanovGenerator D.toUnorientedDiagram) (ℓ : KhovanovLabel) :
    SlotMatch.laterCount ((M.isSplitKink hs).lift g (some ℓ)).state =
      SlotMatch.laterCount g.state + g.state.card := by
  set h := M.isSplitKink hs
  have hB : (h.lift g (some ℓ)).state = g.state.image M.old := by
    rw [← h.sdiff_singleton (h.lift_spec g _).2]
    refine (Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.2
      fun ha => Option.some_ne_none _ ((h.mem_state_lift_iff g _).1 ha))).symm
  rw [hB, laterCount_eq, laterCount_eq, Finset.sum_image fun x _ y _ => fun e =>
    M.old_strictMono.injective e, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  show D'.numCrossings - 1 - (c : ℕ) = D.numCrossings - 1 - (c : ℕ) + 1
  have := M.numCrossings_eq
  have := c.isLt
  omega

/-- **The map of a negative curl** is dual, up to sign, to the one of the mirror image, a positive
curl. -/
theorem unitOnLoop_pairing (M : ReidemeisterOneData D D') (hs : (M.s : ℕ) % 2 = 1)
    (v : KhovanovGenerator D.toUnorientedDiagram → R) {v' w'}
    (h : M.mirror.Corresponds R v' w') :
    mirrorDual R D' (M.unitOnLoop R (heightSign R D v)) ⬝ᵥ w' =
      (-1) ^ (D.numCrossings + D.numNegative) * (mirrorDual R D v ⬝ᵥ v') := by
  set h' := M.mirror.isSplitKink (M.mirror_s_even hs)
  have key : M.unitOnLoop R ∘ₗ heightSign R D = (-1 : R) ^ (D.numCrossings + D.numNegative) •
      mirrorAdjoint (h'.coord (R := R) (some .x)) := by
    refine linearMap_ext_single fun g' => ?_
    obtain ⟨g, rfl⟩ := (mirrorGenerator D).surjective g'
    have hsign : heightSign R D (Pi.single (mirrorGenerator D g) 1) =
        (-1 : R) ^ ((mirrorGenerator D g).state.card + D.numNegative) •
          Pi.single (mirrorGenerator D g) 1 := by
      funext k
      rcases eq_or_ne k (mirrorGenerator D g) with rfl | hk
      · simp [heightSign_apply]
      · simp [heightSign_apply, hk]
    have hcard : (mirrorGenerator D g).state.card + g.state.card = D.numCrossings := by
      rw [mirrorGenerator_state, add_comm]
      exact (Finset.card_add_card_compl g.state).trans (Fintype.card_fin _)
    have hl := laterCount_lift M.mirror (M.mirror_s_even hs) g .x
    rw [LinearMap.comp_apply, hsign, map_smul, M.unitOnLoop_single hs, LinearMap.smul_apply]
    simp only [mirrorAdjoint, LinearMap.comp_apply, LinearEquiv.coe_coe, mirrorEquiv_single,
      map_smul, ReidemeisterOneData.transposeMap_coord_x, mirrorEquiv_symm_single, smul_smul]
    refine congrArg (· • _) ?_
    rw [hl, ← pow_add, ← pow_add]
    exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
  rw [M.mirror.corresponds_iff (M.mirror_s_even hs)] at h
  have hv := (h'.coord_section₁ (hh := (0 : R)) (t := 0) v').2.2
  rw [← h] at hv
  rw [← hv, ← mirrorAdjoint_pairing, show M.unitOnLoop R (heightSign R D v) = _ from
    LinearMap.congr_fun key v, LinearMap.smul_apply, map_smul, smul_dotProduct, smul_eq_mul]

/-- **A negative curl before the last crossing.** -/
theorem exists_isMove_exchanged (M : ReidemeisterOneData D D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (hs : (M.s : ℕ) % 2 = 1) (hn : 0 < D.numCrossings) :
    ∃ ρ, IsMove R (ofPlanar D hD) (ofPlanar D' hD') ρ ∧ ∀ v w,
      ρ (Khovanov.chainsEquiv R D hD v) (Khovanov.chainsEquiv R D' hD' w) → ∀ v' w',
        M.mirror.Corresponds R v' w' →
        (-1) ^ D.numCrossings.choose 2 * (mirrorDual R D v ⬝ᵥ v') =
          -((-1) ^ D'.numCrossings.choose 2 * (mirrorDual R D' w ⬝ᵥ w')) := by
  have hs' := M.mirror_s_even hs
  have hm := Khovanov.isPlanar_linkMirror hD
  have hm' := Khovanov.isPlanar_linkMirror hD'
  have hnum := M.numCrossings_eq
  let P := MirrorPairing.mirrorCode D' hD'
  let c : P.Crossing := M.mirror.crossing
  let a : P.Crossing := M.mirror.old ⟨D.numCrossings - 1, Nat.sub_one_lt_of_lt hn⟩
  have hac : (a : ℕ) + 1 = c := Nat.sub_add_cancel hn
  have hk := CurlRelabelling.val_skipEquiv_swap hac (show (c : ℕ) + 1 = P.numCrossings from hnum)
  let σ : Equiv.Perm P.Crossing := Equiv.swap a c
  have h := isIsoVia_renumber P σ
  -- the curl of the mirror image, in the code with the last two crossings exchanged
  let d : P.Dart := (c, M.mirror.s)
  have hd : P.edge d = P.rot d := CurlMap.edge_curl M.mirror hm'
  have hu : P.isOver d = false := CurlMap.isOver_curl M.mirror hm' hs'
  have hd' : (P.renumber σ).edge (h.dartEquiv d) = (P.renumber σ).rot (h.dartEquiv d) := by
    rw [h.edge_dartEquiv, hd, h.rot_dartEquiv]
  have hu' : (P.renumber σ).isOver (h.dartEquiv d) = false := by rw [h.isOver_dartEquiv, hu]
  have hP : P.resolve c true = MirrorPairing.mirrorCode D hD :=
    CurlMap.resolve_crossing M.mirror hm hm' hs'
  have hQ : (P.renumber σ).resolve (σ c) true = MirrorPairing.mirrorCode D hD := by
    have he : skipEquiv σ c = finCongr rfl := Equiv.ext fun k => Fin.ext (hk k)
    refine Eq.trans (Eq.symm (eq_of_isIsoVia_finCongr (D := P.resolve c true)
      (D' := (P.renumber σ).resolve (σ c) true) rfl ?_)) hP
    exact (congrArg (fun e => (P.resolve c true).IsIsoVia ((P.renumber σ).resolve (σ c) true) e
      fun _ => 0) he).mp (h.resolve c true)
  have hcor := fun v' w' => (CurlMap.corresponds_iff M.mirror hm hm' R hs' v' w').1
  have hw : ∀ v' w', M.mirror.Corresponds R v' w' → ∀ x : EnhancedState P, x.state c = true →
      Khovanov.chainsEquiv R D'.mirror hm' w' x = 0 := fun v' w' h' x hx =>
    (congrFun (hcor v' w' h') x).trans (CurlRelabelling.curlMap_apply_eq_zero hd _ _ hx)
  have hz : ∀ v' w', M.mirror.Corresponds R v' w' → ∀ x, Published3.Khovanov.curlMap R hd' hu'
      (fun T => Khovanov.chainsEquiv R D.mirror hm v' (T.cast hQ)) (EnhancedState.isoEquiv h x) =
        Khovanov.chainsEquiv R D'.mirror hm' w' x := fun v' w' h' x =>
    (CurlRelabelling.curlMap_isoEquiv h hd hu hd' hu' (fun T => congrArg
      (Khovanov.chainsEquiv R D.mirror hm v')
        (CurlRelabelling.cast_isoEquiv (h.resolve c true) hk hP hQ T)) x).trans
      (congrFun (hcor v' w' h') x).symm
  have std := StandardMoves.isStandardMove_curl (R := R) hd' hu' hQ
    (o := ofLinkOrientation D.mirror hm)
    (o' := P.renumberOrientation σ (ofLinkOrientation D'.mirror hm')) (fun k k' i hkk => ?_)
    fun _ _ _ => rfl
  · refine ⟨_, .isotopy (ofIsIsoVia (MirrorPairing.isIsoVia D hD))
      (ofIsIsoVia (h.mirror.symm.trans (MirrorPairing.isIsoVia D' hD')))
      (StandardMoves.keepsDirections D hD) ?_ (.mirror std ?_),
      fun v w ⟨u, u', hrel, hu, hu'⟩ v' w' h' => ?_⟩
    · refine ⟨fun k i => Eq.trans ?_ ((StandardMoves.keepsDirections D' hD').1 (σ.symm k) i),
        fun _ => rfl⟩
      refine congrArg (fun t : ZMod 4 => (ofLinkOrientation D' hD').out (σ.symm k, i + t))
        (?_ : (-0 + (if D'.isPositive (σ.symm k) = true then 3 else 1) : ZMod 4) = _)
      rw [neg_zero, zero_add]
      rfl
    · show D'.numCrossings ≠ D.numCrossings + 2
      omega
    · rw [← MirrorPairing.symm_mirrorDual_apply hu v']
      exact (hrel _ _ rfl).trans (MirrorPairing.symm_mirrorDual_renumber (D := D') (hD := hD') hac
        hu' (hz v' w' h') (hw v' w' h'))
  · have hk' : skipEquiv σ c k = k := Fin.ext (hk k)
    have hskip : skip (σ c) k = σ (M.mirror.old k') :=
      (congrArg (skip (σ c)) hk').symm.trans ((skip_skipEquiv σ c k).trans (congrArg σ
        (Fin.ext ((skip_val c k).trans ((if_pos (hkk ▸ k'.isLt)).trans hkk.symm)))))
    refine (congrArg (fun x => (P.renumberOrientation σ (ofLinkOrientation D'.mirror hm')).out
      (x, i)) hskip).trans ((P.out_renumberOrientation σ _ _ i).trans ?_)
    exact (StandardMoves.isOutgoing_congr (M.mirror.isPositive_eq k') i).symm

/-- **A negative curl** is an official move.  Two chains correspond only if the second pairs with
the chains of the positive curl in the mirror image as the chain `ρ₁ v` of the proofs does. -/
theorem exists_isMove (M : ReidemeisterOneData D D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hs : (M.s : ℕ) % 2 = 1) :
    ∃ ρ, IsMove R (ofPlanar D hD) (ofPlanar D' hD') ρ ∧ ∀ v w,
      ρ (Khovanov.chainsEquiv R D hD v) (Khovanov.chainsEquiv R D' hD' w) → ∀ v' w',
        M.mirror.Corresponds R v' w' →
        mirrorDual R D' (M.unitOnLoop R (heightSign R D v)) ⬝ᵥ w' = mirrorDual R D' w ⬝ᵥ w' := by
  have hκ : (-1 : R) ^ D'.numCrossings.choose 2 =
      (-1) ^ D.numCrossings * (-1) ^ D.numCrossings.choose 2 := by
    rw [← M.numCrossings_eq, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
  have hone : ∀ m : ℕ, (-1 : R) ^ m * (-1) ^ m = 1 := fun m => by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have ha := hone D.numCrossings
  have hb := hone (D.numCrossings.choose 2)
  rcases Nat.even_or_odd D.numNegative with hneg | hneg
  · obtain ⟨ρ₀, h₀, hρ₀⟩ := StandardMoves.exists_isStandardMove_curl (R := R) M.mirror
      (Khovanov.isPlanar_linkMirror hD) (Khovanov.isPlanar_linkMirror hD') (M.mirror_s_even hs)
    obtain ⟨ρ, h, hρ⟩ := StandardMoves.exists_isMove_mirror hD hD' h₀ (by
      have := M.numCrossings_eq
      omega)
    refine ⟨ρ, h, fun v w hvw v' w' h' => ?_⟩
    have := hρ v w hvw v' w' ((hρ₀ v' w').2 h')
    rw [hκ] at this
    rw [unitOnLoop_pairing M hs v h', pow_add, hneg.neg_one_pow]
    generalize (-1 : R) ^ D.numCrossings = a, (-1 : R) ^ D.numCrossings.choose 2 = b,
      mirrorDual R D v ⬝ᵥ v' = x, mirrorDual R D' w ⬝ᵥ w' = y at *
    linear_combination a * b * this - a * x * hb + y * (b * b * ha + hb)
  · obtain ⟨ρ, h, hρ⟩ := exists_isMove_exchanged (R := R) M hD hD' hs
      (hneg.pos.trans_le ((Finset.card_le_univ _).trans (Fintype.card_fin _).le))
    refine ⟨ρ, h, fun v w hvw v' w' h' => ?_⟩
    have := hρ v w hvw v' w' h'
    rw [hκ] at this
    rw [unitOnLoop_pairing M hs v h', pow_add, hneg.neg_one_pow]
    generalize (-1 : R) ^ D.numCrossings = a, (-1 : R) ^ D.numCrossings.choose 2 = b,
      mirrorDual R D v ⬝ᵥ v' = x, mirrorDual R D' w ⬝ᵥ w' = y at *
    linear_combination -(a * b) * this + a * x * hb + y * (b * b * ha + hb)

end Published3.Links.NegativeCurl
