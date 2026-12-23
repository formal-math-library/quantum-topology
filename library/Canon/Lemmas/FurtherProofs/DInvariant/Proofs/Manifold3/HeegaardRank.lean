import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Manifold3.HandlebodyFrontierPush
import Canon.Lemmas.Manifold3.Heegaard

/-!
# The rank of the fundamental group is at most the Heegaard genus

In the handlebody `P × [0, 1]` a path between two points of the boundary surface is homotopic,
relative to its ends, to a path in the surface: push it down to height `0`.  A neighbourhood of
the first piece of a Heegaard splitting retracts to this piece, moving points inside the second.
So, after a subdivision, every path between two points of the first piece is homotopic to a path
in it, and the free group of the first handlebody maps onto the fundamental group.

## Main results

* `FurtherProofs.DInvariant.Manifold3.IsHeegaardSplitting.exists_path_fst_homotopic`: paths
  between points of the first piece are homotopic to paths in it. -/

noncomputable section

open Set Topology unitInterval

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

open FurtherProofs.DInvariant

/-- A class of paths with a representative in a set. -/
private def HasRep {X : Type*} [TopologicalSpace X] (S : Set X) {a b : X}
    (P : Path.Homotopic.Quotient a b) : Prop :=
  ∃ q : Path a b, (∀ t, q t ∈ S) ∧ Path.Homotopic.Quotient.mk q = P

section HasRep

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {a b c : X}

private theorem HasRep.trans {P : Path.Homotopic.Quotient a b} {Q : Path.Homotopic.Quotient b c}
    (hP : HasRep S P) (hQ : HasRep S Q) : HasRep S (P.trans Q) := by
  obtain ⟨p, hp, rfl⟩ := hP
  obtain ⟨q, hq, rfl⟩ := hQ
  exact ⟨p.trans q, Path.trans_mem hp hq, Path.Homotopic.Quotient.mk_trans p q⟩

private theorem HasRep.symm {P : Path.Homotopic.Quotient a b} (hP : HasRep S P) :
    HasRep S P.symm := by
  obtain ⟨p, hp, rfl⟩ := hP
  exact ⟨p.symm, fun t => hp _, Path.Homotopic.Quotient.mk_symm p⟩

private theorem quotient_trans_symm (P : Path.Homotopic.Quotient a b)
    (Q : Path.Homotopic.Quotient b c) : (P.trans Q).symm = Q.symm.trans P.symm := by
  induction P using Path.Homotopic.Quotient.ind with | _ p =>
  induction Q using Path.Homotopic.Quotient.ind with | _ q =>
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_symm]

end HasRep

/-- The point of the standard handlebody below a given one, at height `0`. -/
private def floorMap (g : ℕ) : C(↥(handlebody g), ↥(handlebody g)) :=
  ⟨fun p => ⟨(p.1.1, 0), p.2.1, left_mem_Icc.2 zero_le_one⟩, by fun_prop⟩

/-- Pushing down to height `0`. -/
private def floorHomotopy (g : ℕ) :
    (ContinuousMap.id ↥(handlebody g)).Homotopy (floorMap g) where
  toFun x := ⟨(x.2.1.1, (1 - (x.1 : ℝ)) * x.2.1.2), x.2.2.1,
    mul_nonneg (sub_nonneg.2 x.1.2.2) x.2.2.2.1,
    mul_le_one₀ (sub_le_self _ x.1.2.1) x.2.2.2.1 x.2.2.2.2⟩
  continuous_toFun := by fun_prop
  map_zero_left p := Subtype.ext (by simp)
  map_one_left p := Subtype.ext (by simp [floorMap])

private theorem floorMap_mem_frontier (g : ℕ) (p : ↥(handlebody g)) :
    (floorMap g p : ℂ × ℝ) ∈ frontier (handlebody g) := by
  refine ⟨subset_closure (floorMap g p).2, fun hi => ?_⟩
  have h : (p.1.1, (0 : ℝ)) ∈ interior (discWithHoles g ×ˢ Icc (0 : ℝ) 1) := hi
  rw [interior_prod_eq, interior_Icc] at h
  exact lt_irrefl (0 : ℝ) h.2.1

/-- In the standard handlebody a path between two points of the boundary surface, joined inside
the surface to the points below them, is homotopic to a path in the surface. -/
private theorem exists_frontier_homotopic {g : ℕ} {a b : ↥(handlebody g)} (γ : Path a b)
    (α : Path a (floorMap g a)) (β : Path b (floorMap g b))
    (hα : ∀ t, (α t : ℂ × ℝ) ∈ frontier (handlebody g))
    (hβ : ∀ t, (β t : ℂ × ℝ) ∈ frontier (handlebody g)) :
    HasRep {p : ↥(handlebody g) | (p : ℂ × ℝ) ∈ frontier (handlebody g)}
      (Path.Homotopic.Quotient.mk γ) := by
  let F := floorHomotopy g
  let ev : ∀ x : ↥(handlebody g), Path x (floorMap g x) := fun x =>
    { toFun := fun t => F (t, x)
      continuous_toFun := F.continuous.comp (by fun_prop)
      source' := F.apply_zero x
      target' := F.apply_one x }
  have key : ∀ {x y : ↥(handlebody g)} (p : Path x y),
      (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk (ev y)) =
        (Path.Homotopic.Quotient.mk (ev x)).trans
          (Path.Homotopic.Quotient.mk (p.map (floorMap g).continuous)) := fun {x y} p => by
    have h : (p.trans (ev y)).Homotopic ((ev x).trans (p.map (floorMap g).continuous)) :=
      Path.Homotopic.map_trans_evalAt F p
    simpa only [Path.Homotopic.Quotient.mk_trans] using Path.Homotopic.Quotient.eq.2 h
  have hev : ∀ {x : ↥(handlebody g)} (δ : Path x (floorMap g x)),
      (∀ t, (δ t : ℂ × ℝ) ∈ frontier (handlebody g)) →
      HasRep {p : ↥(handlebody g) | (p : ℂ × ℝ) ∈ frontier (handlebody g)}
        (Path.Homotopic.Quotient.mk (ev x)) := by
    intro x δ hδ
    have hfl : ∀ t, ev (floorMap g x) t = floorMap g x := fun t =>
      Subtype.ext (Prod.ext rfl (mul_zero _))
    refine ⟨(δ.trans (ev (floorMap g x))).trans (δ.map (floorMap g).continuous).symm,
      Path.trans_mem (Path.trans_mem hδ fun t => ?_) fun t => floorMap_mem_frontier g _, ?_⟩
    · rw [hfl]
      exact floorMap_mem_frontier g x
    · rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, key δ,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  have hγ : Path.Homotopic.Quotient.mk γ =
      ((Path.Homotopic.Quotient.mk (ev a)).trans
        (Path.Homotopic.Quotient.mk (γ.map (floorMap g).continuous))).trans
          (Path.Homotopic.Quotient.mk (ev b)).symm := by
    rw [← key γ, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  rw [hγ]
  exact ((hev α hα).trans ⟨_, fun t => floorMap_mem_frontier g _, rfl⟩).trans (hev β hβ).symm

namespace IsHeegaardSplitting

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

private theorem isPathConnected_inter (h : IsHeegaardSplitting g H₁ H₂) :
    IsPathConnected (H₁ ∩ H₂) := by
  obtain ⟨eS⟩ := h.nonempty_homeomorph_inter_standard
  have : PathConnectedSpace (Surface.standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g)
  exact isPathConnected_iff_pathConnectedSpace.2
    (eS.symm.surjective.pathConnectedSpace eS.symm.continuous)

private theorem isPathConnected_snd (h : IsHeegaardSplitting g H₁ H₂) : IsPathConnected H₂ := by
  obtain ⟨e, -⟩ := h.exists_homeomorph_snd
  have : PathConnectedSpace ↥(handlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_handlebody g)
  exact isPathConnected_iff_pathConnectedSpace.2
    (e.symm.surjective.pathConnectedSpace e.symm.continuous)

/-- A path of the second piece between points of the surface is homotopic to one in the first. -/
private theorem hasRep_of_forall_mem_snd (h : IsHeegaardSplitting g H₁ H₂) {a b : M}
    (p : Path a b) (hp : ∀ t, p t ∈ H₂) (ha : a ∈ H₁) (hb : b ∈ H₁) :
    HasRep H₁ (Path.Homotopic.Quotient.mk p) := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_snd
  have haS : a ∈ H₁ ∩ H₂ := ⟨ha, p.source ▸ hp 0⟩
  have hbS : b ∈ H₁ ∩ H₂ := ⟨hb, p.target ▸ hp 1⟩
  let f : C(↥(handlebody g), M) :=
    ⟨fun q => (e.symm q : M), continuous_subtype_val.comp e.symm.continuous⟩
  have hf : ∀ q : ↥(handlebody g), f q ∈ H₁ ↔ (q : ℂ × ℝ) ∈ frontier (handlebody g) := fun q => by
    show (e.symm q : M) ∈ H₁ ↔ _
    rw [he, e.apply_symm_apply]
  let γ : Path (e ⟨a, haS.2⟩) (e ⟨b, hbS.2⟩) :=
    ((p.subtypeMk hp).map e.continuous).cast (by simp) (by simp)
  have hjoin : ∀ (x : M) (hx : x ∈ H₁ ∩ H₂), ∃ α : Path (e ⟨x, hx.2⟩) (floorMap g (e ⟨x, hx.2⟩)),
      ∀ t, (α t : ℂ × ℝ) ∈ frontier (handlebody g) := fun x hx => by
    set y := floorMap g (e ⟨x, hx.2⟩)
    have hy : f y ∈ H₁ ∩ H₂ := ⟨(hf y).2 (floorMap_mem_frontier g _), (e.symm y).2⟩
    obtain ⟨δ, hδ⟩ : JoinedIn (H₁ ∩ H₂) x (f y) := h.isPathConnected_inter.joinedIn x hx _ hy
    refine ⟨((δ.subtypeMk fun t => (hδ t).2).map e.continuous).cast (by simp) (by simp [f]),
      fun t => ?_⟩
    exact (he _).1 (hδ t).1
  obtain ⟨α, hα⟩ := hjoin a haS
  obtain ⟨β, hβ⟩ := hjoin b hbS
  obtain ⟨q, hq, hqγ⟩ := exists_frontier_homotopic γ α β hα hβ
  refine ⟨(q.map f.continuous).cast (by simp [f]) (by simp [f]), fun t => (hf _).2 (hq t), ?_⟩
  have hh : Path.Homotopic (q.map f.continuous) (γ.map f.continuous) :=
    (Path.Homotopic.Quotient.eq.1 hqγ).map f
  refine Path.Homotopic.Quotient.eq.2 ?_
  refine Path.Homotopic.of_forall_eq (p' := q.map f.continuous) (q' := γ.map f.continuous)
    (fun _ => rfl) (fun t => ?_) hh
  exact (congrArg Subtype.val (e.symm_apply_apply ⟨p t, hp t⟩)).symm

/-- **A path between two points of the first piece is homotopic to a path in it.** -/
theorem exists_path_fst_homotopic (h : IsHeegaardSplitting g H₁ H₂) {a₀ b₀ : M} (γ : Path a₀ b₀)
    (ha₀ : a₀ ∈ H₁) (hb₀ : b₀ ∈ H₁) :
    ∃ q : Path a₀ b₀, (∀ t, q t ∈ H₁) ∧ q.Homotopic γ := by
  classical
  obtain ⟨e, he⟩ := h.exists_homeomorph_snd
  obtain ⟨N, G, hN, hfN, hG, hG0, hGfix, hGmem, hG1⟩ := exists_push_frontier_handlebody g
  let C : Set M := Subtype.val '' (e ⁻¹' {p : ↥(handlebody g) | (p : ℂ × ℝ) ∉ N})
  have hC : IsClosed C := h.isClosed_snd.isClosedEmbedding_subtypeVal.isClosedMap _
    (((hN.preimage continuous_subtype_val).isClosed_compl).preimage e.continuous)
  let U : Set M := Cᶜ
  let V : Set M := H₁ᶜ
  have hH₁U : H₁ ⊆ U := fun x hx hxC => by
    obtain ⟨y, hy, rfl⟩ := hxC
    exact hy (hfN ((he y).1 hx))
  have hV2 : V ⊆ H₂ := fun x hx => (h.union_eq_univ.symm.subset (mem_univ x)).resolve_left hx
  have hU2 : ∀ x : ↥H₂, (x : M) ∈ U → (e x : ℂ × ℝ) ∈ N := fun x hx => by
    by_contra hn
    exact hx ⟨x, hn, rfl⟩
  -- the deformation of the open set into the first piece
  let K : I × ↥(H₂ ∩ U) → ↥H₂ := fun z => e.symm ⟨G ((z.1 : ℝ), (e ⟨z.2, z.2.2.1⟩ : ℂ × ℝ)),
    hGmem z.1 z.1.2 _ ⟨(e _).2, hU2 _ z.2.2.2⟩⟩
  have hK : Continuous K := by
    refine e.symm.continuous.comp (Continuous.subtype_mk (hG.comp ?_) _)
    exact (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
      (e.continuous.comp ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
  have hKfix : ∀ z : I × ↥(H₂ ∩ U), (z.2 : M) ∈ H₁ → (K z : M) = z.2 := fun z hx => by
    simp only [K, hGfix _ _ ((he ⟨z.2, z.2.2.1⟩).1 hx), Subtype.coe_eta, e.symm_apply_apply]
  let D : I × ↥U → M := fun z => if hx : (z.2 : M) ∈ H₁ then z.2 else
    K (z.1, ⟨z.2, hV2 hx, z.2.2⟩)
  have hD2 : ∀ (z : I × ↥U) (hx : (z.2 : M) ∈ H₂), D z = K (z.1, ⟨z.2, hx, z.2.2⟩) := by
    intro z hx
    simp only [D]
    split_ifs with h1
    · exact (hKfix (z.1, ⟨z.2, hx, z.2.2⟩) h1).symm
    · rfl
  have hD : Continuous D := by
    rw [← continuousOn_univ]
    have hcov : (univ : Set (I × ↥U)) =
        {z : I × ↥U | (z.2 : M) ∈ H₁} ∪ {z : I × ↥U | (z.2 : M) ∈ H₂} :=
      (eq_univ_of_forall fun (z : I × ↥U) =>
        (h.union_eq_univ.symm.subset (mem_univ (z.2 : M)))).symm
    rw [hcov]
    have hc : Continuous fun z : I × ↥U => (z.2 : M) := by fun_prop
    refine ContinuousOn.union_of_isClosed ?_ ?_ (h.isClosed_fst.preimage hc)
      (h.isClosed_snd.preimage hc)
    · exact hc.continuousOn.congr fun z hz => dif_pos hz
    · rw [continuousOn_iff_continuous_domRestrict]
      have he2 : ({z : I × ↥U | (z.2 : M) ∈ H₂}.domRestrict D) =
          fun z => (K (z.1.1, ⟨z.1.2, z.2, z.1.2.2⟩) : M) := funext fun z => hD2 z.1 z.2
      rw [he2]
      exact continuous_subtype_val.comp (hK.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((hc.comp continuous_subtype_val).subtype_mk (p := fun y => y ∈ H₂ ∩ U)
          fun (z : ↥{z : I × ↥U | (z.2 : M) ∈ H₂}) => ⟨z.2, z.1.2.2⟩)))
  let ι : C(↥U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(↥U, M) := ⟨fun x => D (1, x), hD.comp (by fun_prop)⟩
  have hr : ∀ x, r x ∈ H₁ := fun x => by
    by_cases hx : (x : M) ∈ H₁
    · show D (1, x) ∈ H₁
      rwa [show D (1, x) = x from dif_pos hx]
    · show D (1, x) ∈ H₁
      rw [hD2 (1, x) (hV2 hx), he, e.apply_symm_apply]
      simpa using hG1 _ ⟨(e _).2, hU2 _ x.2⟩
  let F : ι.Homotopy r :=
    { toFun := D
      continuous_toFun := hD
      map_zero_left := fun x => by
        by_cases hx : (x : M) ∈ H₁
        · exact dif_pos hx
        · rw [hD2 (0, x) (hV2 hx)]
          simp [K, hG0, ι]
      map_one_left := fun x => rfl }
  let ev : ∀ x : ↥U, Path (x : M) (r x) := fun x =>
    { toFun := fun t => D (t, x)
      continuous_toFun := hD.comp (by fun_prop)
      source' := F.apply_zero x
      target' := rfl }
  -- connecting paths from the first piece, inside the second where possible
  have hex : ∀ x : M, ∃ (y : M) (p : Path y x), y ∈ H₁ ∧ (x ∈ H₁ → y = x ∧ ∀ t, p t = x) ∧
      (x ∈ H₂ → ∀ t, p t ∈ H₂) := fun x => by
    by_cases hx : x ∈ H₁
    · exact ⟨x, Path.refl x, hx, fun _ => ⟨rfl, fun _ => rfl⟩, fun h2 _ => h2⟩
    · obtain ⟨y, hy⟩ := h.inter_nonempty
      obtain ⟨p, hp⟩ := h.isPathConnected_snd.joinedIn y hy.2 x (hV2 hx)
      exact ⟨y, p, hy.1, fun h1 => absurd h1 hx, fun _ => hp⟩
  choose π c hπ hc1 hc2 using hex
  -- the connected track of a point of the open set
  have hends : ∀ x : ↥U,
      HasRep H₁ (Path.Homotopic.Quotient.mk ((c x).trans (ev x))) := fun x => by
    by_cases hx : (x : M) ∈ H₂
    · refine h.hasRep_of_forall_mem_snd _ (Path.trans_mem (hc2 _ hx) fun t => ?_) (hπ _) (hr x)
      show D (t, x) ∈ H₂
      rw [hD2 _ hx]
      exact Subtype.coe_prop _
    · have hx1 : (x : M) ∈ H₁ := (h.union_eq_univ.symm.subset (mem_univ _)).resolve_right hx
      refine ⟨_, Path.trans_mem (fun t => ?_) (fun t => ?_), rfl⟩
      · rwa [(hc1 _ hx1).2 t]
      · show D (t, x) ∈ H₁
        rwa [show D (t, x) = x from dif_pos hx1]
  -- conjugated pieces
  let Good : ∀ {a b : M}, Path a b → Prop := fun {a b} p =>
    HasRep H₁ (((Path.Homotopic.Quotient.mk (c a)).trans (Path.Homotopic.Quotient.mk p)).trans
      (Path.Homotopic.Quotient.mk (c b)).symm)
  have hgoodV : ∀ {a b : M} (p : Path a b), (∀ t, p t ∈ V) → Good p := fun {a b} p hp => by
    show HasRep H₁ _
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans]
    refine h.hasRep_of_forall_mem_snd _ (Path.trans_mem (Path.trans_mem (hc2 a ?_)
      fun t => hV2 (hp t)) fun t => hc2 b ?_ _) (hπ a) (hπ b)
    · exact p.source ▸ hV2 (hp 0)
    · exact p.target ▸ hV2 (hp 1)
  have hgoodU : ∀ {a b : M} (p : Path a b), (∀ t, p t ∈ U) → Good p := fun {a b} p hp => by
    let a' : ↥U := ⟨a, p.source ▸ hp 0⟩
    let b' : ↥U := ⟨b, p.target ▸ hp 1⟩
    let p' : Path a' b' := p.subtypeMk hp
    have hnat : (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk (ev b')) =
        (Path.Homotopic.Quotient.mk (ev a')).trans
          (Path.Homotopic.Quotient.mk (p'.map r.continuous)) := by
      have h0 : (p.trans (ev b')).Homotopic ((ev a').trans (p'.map r.continuous)) :=
        Path.Homotopic.map_trans_evalAt F p'
      simpa only [Path.Homotopic.Quotient.mk_trans] using Path.Homotopic.Quotient.eq.2 h0
    have hval : Path.Homotopic.Quotient.mk p =
        ((Path.Homotopic.Quotient.mk (ev a')).trans
          (Path.Homotopic.Quotient.mk (p'.map r.continuous))).trans
            (Path.Homotopic.Quotient.mk (ev b')).symm := by
      rw [← hnat, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl]
    show HasRep H₁ _
    have := ((hends a').trans ⟨p'.map r.continuous, fun t => hr _, rfl⟩).trans (hends b').symm
    convert this using 1
    rw [hval]
    simp only [Path.Homotopic.Quotient.mk_trans, quotient_trans_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rfl
  -- subdivision
  let cov : Bool → Set I := fun i => if i then γ ⁻¹' U else γ ⁻¹' V
  have hcov₁ : ∀ i, IsOpen (cov i) := fun i => by
    cases i
    exacts [h.isClosed_fst.isOpen_compl.preimage γ.continuous,
      hC.isOpen_compl.preimage γ.continuous]
  have hcov₂ : (univ : Set I) ⊆ ⋃ i, cov i := fun t _ => by
    by_cases ht : γ t ∈ H₁
    · exact mem_iUnion.2 ⟨true, hH₁U ht⟩
    · exact mem_iUnion.2 ⟨false, ht⟩
  obtain ⟨s, hs0, hsm, ⟨n, hn⟩, hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hcov₁ hcov₂
  have key : ∀ m, Good (γ.subpath 0 (s m)) := fun m => by
    induction m with
    | zero =>
      show HasRep H₁ _
      rw [hs0, Path.subpath_self, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
      exact ⟨Path.refl _, fun _ => hπ _, Path.Homotopic.Quotient.mk_refl _⟩
    | succ m ih =>
      have hstep : Good (γ.subpath (s m) (s (m + 1))) := by
        obtain ⟨i, hi⟩ := hs m
        have hr' : ∀ t, ∃ u ∈ Icc (s m) (s (m + 1)),
            γ u = γ.subpath (s m) (s (m + 1)) t := fun t => by
          have hm : γ.subpath (s m) (s (m + 1)) t ∈ range (γ.subpath (s m) (s (m + 1))) :=
            mem_range_self t
          rwa [Path.range_subpath_of_le _ _ _ (hsm (Nat.le_succ m))] at hm
        cases i
        · refine hgoodV _ fun t => ?_
          obtain ⟨u, hu, hu'⟩ := hr' t
          exact hu' ▸ hi hu
        · refine hgoodU _ fun t => ?_
          obtain ⟨u, hu, hu'⟩ := hr' t
          exact hu' ▸ hi hu
      have e1 : Path.Homotopic.Quotient.mk (γ.subpath 0 (s (m + 1))) =
          (Path.Homotopic.Quotient.mk (γ.subpath 0 (s m))).trans
            (Path.Homotopic.Quotient.mk (γ.subpath (s m) (s (m + 1)))) := by
        rw [← Path.Homotopic.Quotient.mk_trans]
        exact (Path.Homotopic.Quotient.eq.2
          ⟨Path.Homotopy.subpathTransSubpath γ 0 (s m) (s (m + 1))⟩).symm
      show HasRep H₁ _
      convert ih.trans hstep using 1
      rw [e1]
      simp only [Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (c (γ (s m)))).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  obtain ⟨q, hq, hqe⟩ := key n
  have h0 : γ 0 = a₀ := γ.source
  have h1 : γ (s n) = b₀ := by rw [hn n le_rfl, γ.target]
  refine ⟨q.cast ?_ ?_, hq, ?_⟩
  · rw [h0, (hc1 a₀ ha₀).1]
  · rw [h1, (hc1 b₀ hb₀).1]
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans] at hqe
  have hA : (((Path.refl a₀).trans γ).trans (Path.refl b₀).symm).Homotopic γ := by
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
  refine Path.Homotopic.trans (p₁ := ((Path.refl a₀).trans γ).trans (Path.refl b₀).symm)
    (Path.Homotopic.of_forall_eq (q' := ((c (γ 0)).trans (γ.subpath 0 (s n))).trans
      (c (γ (s n))).symm) (fun _ => rfl) (fun t => ?_) (Path.Homotopic.Quotient.eq.1 hqe)) hA
  have hc0 : ∀ u, c (γ 0) u = a₀ := fun u =>
    ((hc1 _ (show γ 0 ∈ H₁ by rwa [h0])).2 u).trans h0
  have hcn : ∀ u, c (γ (s n)) u = b₀ := fun u =>
    ((hc1 _ (show γ (s n) ∈ H₁ by rwa [h1])).2 u).trans h1
  have hsub : ∀ u, γ.subpath 0 (s n) u = γ u := fun u => by
    rw [hn n le_rfl]
    simp [Path.subpath]
  simp only [Path.trans_apply, Path.symm_apply, Path.refl_apply, Function.comp_apply, hc0, hcn,
    hsub]

end IsHeegaardSplitting

end FurtherProofs.DInvariant.Manifold3
