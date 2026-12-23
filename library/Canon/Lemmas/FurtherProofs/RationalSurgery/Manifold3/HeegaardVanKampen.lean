/-
Homomorphisms of the groups of the two pieces of a Heegaard splitting of a simply connected space.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold3.HandlebodyFrontierPush
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.FurtherProofs.RationalSurgery.FundamentalGroup.VanKampenCollar

/-!
# A Heegaard splitting of a simply connected space

Two homomorphisms of the fundamental groups of the pieces of a Heegaard splitting to a
commutative group which agree on the group of the Heegaard surface come from the group of the
whole space.  So, when the space is simply connected, they are trivial.

The pieces are closed.  A neighbourhood of the surface in the second piece is pushed into the
surface; this gives an open set which retracts to the first piece and covers the space together
with the open complement of the first piece, and the cocycle form of the theorem of Seifert and
van Kampen applies to paths.

## Main results

* `Manifold3.IsHeegaardSplitting.eq_one_of_simplyConnected`: such homomorphisms are trivial.
-/

noncomputable section

open Set Topology MulOpposite
open scoped unitInterval

namespace FurtherProofs.RationalSurgery.Manifold3.IsHeegaardSplitting

open _root_.Manifold3
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M] {g : ℕ}
  {H₁ H₂ : Set M} {A : Type*} [CommGroup A]

/-- A homomorphism on the group of the first piece which extends over the surface to the group of
the second piece is trivial, when the space is simply connected. -/
theorem eq_one_of_simplyConnected_fst (h : IsHeegaardSplitting g H₁ H₂) {x₀ : M}
    (hx₀ : x₀ ∈ H₁ ∩ H₂) (f₁ : FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩ →* A)
    (f₂ : FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩ →* A)
    (hf : f₁.comp (FundamentalGroup.map
        (⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ :
          C(↥(H₁ ∩ H₂), ↥H₁)) ⟨x₀, hx₀⟩) =
      f₂.comp (FundamentalGroup.map
        (⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
          C(↥(H₁ ∩ H₂), ↥H₂)) ⟨x₀, hx₀⟩)) : f₁ = 1 := by
  classical
  obtain ⟨e, he⟩ := h.exists_homeomorph_snd
  obtain ⟨N, G, hN, hfN, hG, hG0, hGfix, hGmem, hG1⟩ := exists_push_frontier_handlebody g
  -- the open sets
  let C : Set M := Subtype.val '' (e ⁻¹' {p : ↥(handlebody g) | (p : ℂ × ℝ) ∉ N})
  have hC : IsClosed C := h.isClosed_snd.isClosedEmbedding_subtypeVal.isClosedMap _
    (((hN.preimage continuous_subtype_val).isClosed_compl).preimage e.continuous)
  have hCH : ∀ x : ↥H₂, (x : M) ∈ H₁ → (x : M) ∉ C := by
    rintro x hx ⟨y, hy, hyx⟩
    obtain rfl : y = x := Subtype.ext hyx
    exact hy (hfN ((he y).1 hx))
  let U : Set M := Cᶜ
  let V : Set M := H₁ᶜ
  have hH₁U : H₁ ⊆ U := fun x hx hxC => by
    obtain ⟨y, hy, rfl⟩ := hxC
    exact hCH y hx ⟨y, hy, rfl⟩
  have hV2 : V ⊆ H₂ := fun x hx => by
    have := h.union_eq_univ.symm.subset (mem_univ x)
    exact this.resolve_left hx
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ H₁
    · exact Or.inl (hH₁U hx)
    · exact Or.inr hx
  have hU2 : ∀ x : ↥H₂, (x : M) ∈ U → (e x : ℂ × ℝ) ∈ N := fun x hx => by
    by_contra hn
    exact hx ⟨x, hn, rfl⟩
  -- the push of the second piece
  let K : I → ↥(H₂ ∩ U) → ↥H₂ := fun u x => e.symm ⟨G ((u : ℝ), (e ⟨x, x.2.1⟩ : ℂ × ℝ)),
    hGmem u u.2 _ ⟨(e _).2, hU2 _ x.2.2⟩⟩
  have hK : Continuous (Function.uncurry K) := by
    refine e.symm.continuous.comp (Continuous.subtype_mk (hG.comp ?_) _)
    exact (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
      (e.continuous.comp ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
  have hK0 : ∀ x : ↥(H₂ ∩ U), K 0 x = ⟨x.1, x.2.1⟩ := fun x => by
    simp [K, hG0]
  have hK1 : ∀ x : ↥(H₂ ∩ U), (K 1 x : M) ∈ H₁ := fun x => by
    rw [he, e.apply_symm_apply]
    simpa using hG1 _ ⟨(e _).2, hU2 _ x.2.2⟩
  have hKfix : ∀ (u : I) (x : ↥(H₂ ∩ U)), (x : M) ∈ H₁ → K u x = ⟨x.1, x.2.1⟩ := fun u x hx => by
    simp only [K]
    rw [e.symm_apply_eq]
    exact Subtype.ext (hGfix _ _ ((he ⟨x.1, x.2.1⟩).1 hx))
  -- the retraction of the open set on the first piece
  let R : ↥U → ↥H₁ := fun x => if hx : (x : M) ∈ H₁ then ⟨x, hx⟩ else
    ⟨K 1 ⟨x, hV2 hx, x.2⟩, hK1 _⟩
  have hR2 : ∀ (x : ↥U) (hx : (x : M) ∈ H₂), (R x : M) = K 1 ⟨x, hx, x.2⟩ := fun x hx => by
    simp only [R]
    split_ifs with h1
    · rw [hKfix 1 ⟨x, hx, x.2⟩ h1]
    · rfl
  have hR : Continuous R := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff, ← continuousOn_univ]
    have hcov : (univ : Set ↥U) = {x : ↥U | (x : M) ∈ H₁} ∪ {x : ↥U | (x : M) ∈ H₂} := by
      refine (eq_univ_of_forall fun x => ?_).symm
      exact (h.union_eq_univ.symm.subset (mem_univ (x : M)))
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (h.isClosed_fst.preimage continuous_subtype_val)
      (h.isClosed_snd.preimage continuous_subtype_val)
    · refine continuous_subtype_val.continuousOn.congr fun x hx => ?_
      simp [R, show (x : M) ∈ H₁ from hx]
    · rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr ?_ fun x => (hR2 x.1 x.2).symm
      exact continuous_subtype_val.comp (hK.comp (continuous_const.prodMk
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          (p := fun y => y ∈ H₂ ∩ U) fun x => ⟨x.2, x.1.2⟩)))
  -- connecting paths, through the surface to the points of the surface
  obtain ⟨e₁, -⟩ := h.exists_homeomorph_fst
  obtain ⟨eS⟩ := h.nonempty_homeomorph_inter_standard
  have : PathConnectedSpace (Surface.standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g)
  have : PathConnectedSpace ↥(handlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_handlebody g)
  have : PathConnectedSpace ↥(H₁ ∩ H₂) := eS.symm.surjective.pathConnectedSpace eS.symm.continuous
  have : PathConnectedSpace ↥H₁ := e₁.symm.surjective.pathConnectedSpace e₁.symm.continuous
  have : PathConnectedSpace ↥H₂ := e.symm.surjective.pathConnectedSpace e.symm.continuous
  let i₁ : C(↥(H₁ ∩ H₂), ↥H₁) :=
    ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
  let i₂ : C(↥(H₁ ∩ H₂), ↥H₂) :=
    ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
  let b : ↥(H₁ ∩ H₂) := ⟨x₀, hx₀⟩
  let η : ∀ x : ↥(H₁ ∩ H₂), Path b x := fun x =>
    if hx : x = b then (Path.refl b).cast rfl hx else PathConnectedSpace.somePath b x
  let η₁ : ∀ x : ↥H₁, Path (i₁ b) x := fun x =>
    if hx : (x : M) ∈ H₂ then ((η ⟨x, x.2, hx⟩).map i₁.continuous).cast rfl rfl
    else PathConnectedSpace.somePath _ x
  let η₂ : ∀ x : ↥H₂, Path (i₂ b) x := fun x =>
    if hx : (x : M) ∈ H₁ then ((η ⟨x, hx, x.2⟩).map i₂.continuous).cast rfl rfl
    else PathConnectedSpace.somePath _ x
  let P₁ := VanKampen.homFun η₁ f₁
  let P₂ := VanKampen.homFun η₂ f₂
  have hS : ∀ {a c : ↥(H₁ ∩ H₂)} (p : Path a c),
      P₁ _ _ (p.map i₁.continuous) = P₂ _ _ (p.map i₂.continuous) := by
    intro a c p
    have e1 : VanKampen.conjLoop η₁ (p.map i₁.continuous) =
        (VanKampen.conjLoop η p).map i₁.continuous := by
      have ha : η₁ (i₁ a) = (η a).map i₁.continuous := by
        simp only [η₁, dif_pos (show (i₁ a : M) ∈ H₂ from a.2.2)]
        rfl
      have hc : η₁ (i₁ c) = (η c).map i₁.continuous := by
        simp only [η₁, dif_pos (show (i₁ c : M) ∈ H₂ from c.2.2)]
        rfl
      simp [VanKampen.conjLoop, ha, hc, Path.map_trans, Path.map_symm]
    have e2 : VanKampen.conjLoop η₂ (p.map i₂.continuous) =
        (VanKampen.conjLoop η p).map i₂.continuous := by
      have ha : η₂ (i₂ a) = (η a).map i₂.continuous := by
        simp only [η₂, dif_pos (show (i₂ a : M) ∈ H₁ from a.2.1)]
        rfl
      have hc : η₂ (i₂ c) = (η c).map i₂.continuous := by
        simp only [η₂, dif_pos (show (i₂ c : M) ∈ H₁ from c.2.1)]
        rfl
      simp [VanKampen.conjLoop, ha, hc, Path.map_trans, Path.map_symm]
    simp only [P₁, P₂, VanKampen.homFun, e1, e2]
    exact congrArg op (DFunLike.congr_fun hf (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (VanKampen.conjLoop η p))))
  -- the value of the second function on the track of a point, and the glued function
  let track : ∀ (a : M) (ha : a ∈ H₂ ∩ U), Path (⟨a, ha.1⟩ : ↥H₂) (K 1 ⟨a, ha⟩) := fun a ha =>
    { toFun := fun u => K u ⟨a, ha⟩
      continuous_toFun := hK.comp (continuous_id.prodMk continuous_const)
      source' := hK0 _
      target' := rfl }
  let c : M → Aᵐᵒᵖ := fun a => if ha : a ∈ H₂ ∩ U then P₂ _ _ (track a ha) else 1
  let ΦU : ∀ (a b : M) (p : Path a b), (∀ t, p t ∈ U) → Aᵐᵒᵖ := fun a b p hp =>
    P₁ _ _ ((p.subtypeMk hp).map hR)
  let ΦV : ∀ (a b : M) (p : Path a b), (∀ t, p t ∈ V) → Aᵐᵒᵖ := fun a b p hp =>
    (c a)⁻¹ * P₂ _ _ (p.subtypeMk fun t => hV2 (hp t)) * c b
  have hagree : ∀ (a b : M) (p : Path a b) (hp : ∀ t, p t ∈ U) (hp' : ∀ t, p t ∈ V),
      ΦU a b p hp = ΦV a b p hp' := by
    intro a d p hp hp'
    have hq : ∀ t, p t ∈ H₂ ∩ U := fun t => ⟨hV2 (hp' t), hp t⟩
    have ha : a ∈ H₂ ∩ U := by simpa using hq 0
    have hd : d ∈ H₂ ∩ U := by simpa using hq 1
    -- the pushed path in the surface
    let r : Path (⟨K 1 ⟨a, ha⟩, hK1 _, (K 1 ⟨a, ha⟩).2⟩ : ↥(H₁ ∩ H₂))
        ⟨K 1 ⟨d, hd⟩, hK1 _, (K 1 ⟨d, hd⟩).2⟩ :=
      { toFun := fun t => ⟨K 1 ⟨p t, hq t⟩, hK1 _, (K 1 _).2⟩
        continuous_toFun := (continuous_subtype_val.comp (hK.comp (continuous_const.prodMk
          (p.continuous.subtype_mk hq)))).subtype_mk _
        source' := by simp
        target' := by simp }
    have e1 : ΦU a d p hp = P₁ _ _ (r.map i₁.continuous) :=
      VanKampen.congr_of_forall_eq P₁ _ _ fun t => Subtype.ext (hR2 _ (hV2 (hp' t)))
    let F : C(I × I, ↥H₂) := ⟨fun z => K z.1 ⟨p z.2, hq z.2⟩,
      hK.comp (continuous_fst.prodMk ((p.continuous.comp continuous_snd).subtype_mk
        (p := fun y => y ∈ H₂ ∩ U) fun z => hq z.2))⟩
    have hc2 : VanKampen.IsCocycleOn (univ : Set ↥H₂) P₂ :=
      VanKampen.isCocycleOn_of_mul_of_homotopic (VanKampen.homFun_trans η₂ f₂)
        (VanKampen.homFun_eq_of_homotopic η₂ f₂) _
    have hrect := hc2.rectangle F (s := 0) (s' := 1) (t := 0) (t' := 1) zero_le_one zero_le_one
      fun _ _ => mem_univ _
    have h1 : P₂ _ _ (VanKampen.hEdge F 0 0 1) = P₂ _ _ (p.subtypeMk fun t => hV2 (hp' t)) := by
      refine VanKampen.congr_of_forall_eq P₂ _ _ fun t => ?_
      show K 0 ⟨p (Icc.convexComb 0 1 t), _⟩ = _
      rw [hK0]
      exact Subtype.ext (by simp)
    have h2 : P₂ _ _ (VanKampen.vEdge F 0 1 1) = c d := by
      simp only [c, dif_pos hd]
      refine VanKampen.congr_of_forall_eq P₂ _ _ fun t => ?_
      show K (Icc.convexComb 0 1 t) ⟨p 1, _⟩ = K t _
      simp
    have h3 : P₂ _ _ (VanKampen.vEdge F 0 1 0) = c a := by
      simp only [c, dif_pos ha]
      refine VanKampen.congr_of_forall_eq P₂ _ _ fun t => ?_
      show K (Icc.convexComb 0 1 t) ⟨p 0, _⟩ = K t _
      simp
    have h4 : P₂ _ _ (VanKampen.hEdge F 1 0 1) = P₂ _ _ (r.map i₂.continuous) := by
      refine VanKampen.congr_of_forall_eq P₂ _ _ fun t => ?_
      show K 1 ⟨p (Icc.convexComb 0 1 t), _⟩ = _
      refine Subtype.ext ?_
      show _ = (K 1 ⟨p t, _⟩ : M)
      simp
    rw [h1, h2, h3, h4] at hrect
    rw [e1, hS r]
    show _ = (c a)⁻¹ * P₂ _ _ _ * c d
    rw [mul_assoc, hrect, inv_mul_cancel_left]
  let Φ : ∀ a b : M, Path a b → Aᵐᵒᵖ := fun a b p =>
    if hp : ∀ t, p t ∈ U then ΦU a b p hp
    else if hp' : ∀ t, p t ∈ V then ΦV a b p hp' else 1
  have hΦU : ∀ (a b : M) (p : Path a b) (hp : ∀ t, p t ∈ U), Φ a b p = ΦU a b p hp :=
    fun a b p hp => dif_pos hp
  have hΦV : ∀ (a b : M) (p : Path a b) (hp : ∀ t, p t ∈ V), Φ a b p = ΦV a b p hp := by
    intro a b p hp
    by_cases hpU : ∀ t, p t ∈ U
    · rw [hΦU a b p hpU, hagree a b p hpU hp]
    · exact (dif_neg hpU).trans (dif_pos hp)
  have hcU : VanKampen.IsCocycleOn U Φ := by
    refine ⟨fun p q hp hq => ?_, fun p q hp hq hh => ?_⟩
    · rw [hΦU _ _ _ (Path.trans_mem hp hq), hΦU _ _ p hp, hΦU _ _ q hq]
      simp only [ΦU, Path.subtypeMk_trans p q hp hq, Path.map_trans]
      exact VanKampen.homFun_trans η₁ f₁ _ _
    · rw [hΦU _ _ p hp, hΦU _ _ q hq]
      exact VanKampen.homFun_eq_of_homotopic η₁ f₁ _ _ (hh.map ⟨R, hR⟩)
  have hcV : VanKampen.IsCocycleOn V Φ := by
    refine ⟨fun p q hp hq => ?_, fun p q hp hq hh => ?_⟩
    · rw [hΦV _ _ _ (Path.trans_mem hp hq), hΦV _ _ p hp, hΦV _ _ q hq]
      simp only [ΦV, Path.subtypeMk_trans p q (fun t => hV2 (hp t)) fun t => hV2 (hq t)]
      rw [show P₂ _ _ ((p.subtypeMk fun t => hV2 (hp t)).trans (q.subtypeMk fun t => hV2 (hq t))) =
        P₂ _ _ (p.subtypeMk fun t => hV2 (hp t)) * P₂ _ _ (q.subtypeMk fun t => hV2 (hq t))
        from VanKampen.homFun_trans η₂ f₂ _ _]
      group
    · rw [hΦV _ _ p hp, hΦV _ _ q hq]
      simp only [ΦV]
      congr 2
      exact VanKampen.homFun_eq_of_homotopic η₂ f₂ _ _
        (Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
          (hh.map ⟨Set.inclusion hV2, continuous_inclusion hV2⟩))
  obtain ⟨Ψ, hΨ, hΨm, hΨh⟩ :=
    VanKampen.exists_extension hC.isOpen_compl h.isClosed_fst.isOpen_compl hUV hcU hcV
  refine MonoidHom.ext fun α => ?_
  induction α using Quotient.inductionOn with | _ l =>
  let l' : Path x₀ x₀ := l.map continuous_subtype_val
  have hl : ∀ t, l' t ∈ U := fun t => hH₁U (l t).2
  have h1 : Ψ _ _ l' = 1 := by
    have h2 := hΨm (Path.refl x₀) (Path.refl x₀)
    rw [Path.refl_trans_refl] at h2
    rw [hΨh _ _ (SimplyConnectedSpace.paths_homotopic l' (Path.refl x₀)), mul_eq_left.1 h2.symm]
  rw [hΨ l' (Or.inl hl), hΦU _ _ _ hl] at h1
  have h3 : ΦU x₀ x₀ l' hl = P₁ _ _ l := by
    refine VanKampen.congr_of_forall_eq P₁ _ _ fun t => ?_
    simp [R, l']
  rw [h3] at h1
  have hη₀ : η₁ (i₁ b) = Path.refl _ := by
    simp only [η₁, dif_pos (show (i₁ b : M) ∈ H₂ from hx₀.2)]
    ext t
    simp [η, i₁, b]
  rw [show P₁ _ _ l = op (f₁ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) from
    VanKampen.homFun_loop hη₀ f₁ l] at h1
  exact op_injective h1

/-- Homomorphisms of the groups of the two pieces to a commutative group which agree on the
surface are trivial, when the space is simply connected. -/
theorem eq_one_of_simplyConnected (h : IsHeegaardSplitting g H₁ H₂) {x₀ : M}
    (hx₀ : x₀ ∈ H₁ ∩ H₂) (f₁ : FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩ →* A)
    (f₂ : FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩ →* A)
    (hf : f₁.comp (FundamentalGroup.map
        (⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ :
          C(↥(H₁ ∩ H₂), ↥H₁)) ⟨x₀, hx₀⟩) =
      f₂.comp (FundamentalGroup.map
        (⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
          C(↥(H₁ ∩ H₂), ↥H₂)) ⟨x₀, hx₀⟩)) : f₁ = 1 ∧ f₂ = 1 := by
  refine ⟨h.eq_one_of_simplyConnected_fst hx₀ f₁ f₂ hf,
    h.symm.eq_one_of_simplyConnected_fst ⟨hx₀.2, hx₀.1⟩ f₂ f₁ ?_⟩
  let sw : C(↥(H₂ ∩ H₁), ↥(H₁ ∩ H₂)) :=
    ⟨Set.inclusion (inter_comm H₂ H₁).subset, continuous_inclusion (inter_comm H₂ H₁).subset⟩
  let b : ↥(H₂ ∩ H₁) := ⟨x₀, hx₀.2, hx₀.1⟩
  let i₁ : C(↥(H₁ ∩ H₂), ↥H₁) :=
    ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
  let i₂ : C(↥(H₁ ∩ H₂), ↥H₂) :=
    ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
  refine MonoidHom.ext fun α => ?_
  have e := DFunLike.congr_fun hf.symm (FundamentalGroup.map sw b α)
  refine (congrArg f₂ ?_).trans (e.trans (congrArg f₁ ?_))
  · exact FundamentalGroup.map_comp_apply i₂ sw b α
  · exact (FundamentalGroup.map_comp_apply i₁ sw b α).symm

end FurtherProofs.RationalSurgery.Manifold3.IsHeegaardSplitting
