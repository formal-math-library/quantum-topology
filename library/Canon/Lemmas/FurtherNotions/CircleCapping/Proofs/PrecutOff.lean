/-
Cutting annuli off the incoming boundaries of a family of surfaces.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Precaps
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.CutOff

/-!
# Cutting off annuli at incoming boundaries

## Main results

* `FurtherNotions.CircleCapping.IsPrecapping.exists_isComposite`: families of surfaces with constant
  holomorphic annuli at incoming boundaries come from surfaces with incoming closed boundaries.
-/

open Set Filter Topology Function Manifold TopologicalSpace ChainFactorization
open StatementNotions.OpenModuli
open FurtherNotions.OpenClosedModuli (IsBoundedPart)
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {L : Type u} {α β γ δ : OpenClosedBoundary L} {n : ℕ}

/-- A part of a turned family is a part of the family. -/
theorem isBoundedPart_of_turn {Z : OpenClosedFamily α β n} {hZ : IsTurnable Z}
    {U : Opens Z.carrier}
    {a : ∀ k : Fin δ.numClosed ⊕ Fin δ.numOpen, ExtendedSimplex n → collar k → Z.carrier}
    {c : ∀ k : Fin γ.numClosed ⊕ Fin γ.numOpen, ExtendedSimplex n → collar k → Z.carrier}
    (h : IsBoundedPart (γ := turned δ) (δ := turned γ) (turnFamily Z hZ) U a c) :
    IsBoundedPart (γ := γ) (δ := δ) Z U (fun k b z => c k b (turnCollar z))
      fun k b z => a k b (turnCollar z) := by
  have h2 : ∀ {c o : ℕ} {k : Fin c ⊕ Fin o} (z : collar k), collarRadius k z.1 < 2 →
      4 < collarRadius k (turnCollar z).1 := fun {c o k} z hz => by
    have h1 : 1 < collarRadius k z.1 := z.2.1
    rw [collarRadius_turnCollar, lt_div_iff₀ (by linarith)]
    linarith
  have h4 : ∀ {c o : ℕ} {k : Fin c ⊕ Fin o} (z : collar k), 4 < collarRadius k z.1 →
      collarRadius k (turnCollar z).1 < 2 := fun {c o k} z hz => by
    rw [collarRadius_turnCollar, div_lt_iff₀ (by linarith)]
    linarith
  exact
    { isCollar_incoming := fun k => (h.isCollar_outgoing k).comp_turnCollar h2
      isCollar_outgoing := fun k => (h.isCollar_incoming k).comp_turnCollar h4
      incoming_mem := fun k b z => h.outgoing_mem k b _
      outgoing_mem := fun k b z => h.incoming_mem k b _
      exists_le_radius := fun k b x hx => by
        obtain ⟨s, hs, h⟩ := h.exists_radius_le k b x hx
        have h0 : 0 < max s 2 := two_pos.trans_le (le_max_right _ _)
        refine ⟨8 / max s 2, (one_lt_div h0).2 (max_lt hs (by norm_num)),
          h.mono fun y hy z hz => ?_⟩
        have h1 : 1 < collarRadius k z.1 := z.2.1
        have h2 := (hy _ hz).trans (le_max_left s 2)
        rwa [collarRadius_turnCollar, div_le_comm₀ (by linarith) h0] at h2
      exists_radius_le := fun k b x hx => by
        obtain ⟨s, hs, h⟩ := h.exists_le_radius k b x hx
        refine ⟨8 / s, div_lt_self (by norm_num) hs, h.mono fun y hy z hz => ?_⟩
        have h1 : 1 < collarRadius k z.1 := z.2.1
        have h2 := hy _ hz
        rwa [collarRadius_turnCollar, le_div_comm₀ (one_pos.trans hs) (by linarith)] at h2
      eq_of_incoming := fun k k' b z z' => h.eq_of_outgoing k k' b _ _
      eq_of_outgoing := fun k k' b z z' => h.eq_of_incoming k k' b _ _
      radius_le_radius := fun k k' b z w e => by
        have h1 := h.radius_le_radius k' k b _ _ e.symm
        have hz : 1 < collarRadius k z.1 := z.2.1
        have hw : 1 < collarRadius k' w.1 := w.2.1
        rwa [collarRadius_turnCollar, collarRadius_turnCollar,
          div_le_div_iff_of_pos_left (by norm_num) (by linarith) (by linarith)] at h1
      isCompact_core := fun b => by
        refine (congrArg (fun S : Set Z.carrier => IsCompact (U \ S)) ?_).mpr (h.isCompact_core b)
        rw [union_comm]
        refine congrArg₂ (· ∪ ·) (iUnion_congr fun k => ?_) (iUnion_congr fun k => ?_)
        · rw [← image_turnCollar, image_image]
          simp only [turnCollar_turnCollar]
          rfl
        · rw [← image_turnCollar]
          exact image_comp (c k b) turnCollar _
      label_incoming := fun k b z x hx => by
        refine (h.label_outgoing k b _ x hx).trans ?_
        rw [if_congr (turnCollar_apply_one_neg_iff
          (((h.isCollar_outgoing (.inr k)).1.mem_boundary_iff b).1 (hx ▸ x.2))) rfl rfl, ite_not]
      label_outgoing := fun k b z x hx => by
        refine (h.label_incoming k b _ x hx).trans ?_
        rw [if_congr (turnCollar_apply_one_neg_iff
          (((h.isCollar_incoming (.inr k)).1.mem_boundary_iff b).1 (hx ▸ x.2))) rfl rfl, ite_not] }

variable {κ : OpenBoundary L} {Y : OpenClosedFamily κ.1 β n} {W : OpenClosedFamily κ.1 α 0}
  {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin κ.1.numOpen}
  {g : Fin α.numClosed → EuclideanHalfSpace 2 → W.carrier}
  {G : Fin α.numClosed → EuclideanHalfSpace 2 → Y.carrier}

/-- **Cutting off annuli at incoming boundaries**: families of surfaces with constant holomorphic
annuli at the boundaries that come from closed ones are capped. -/
theorem IsPrecapping.exists_isComposite (hW : IsPrecapping W e g)
    (hG : HasAnnuli Y (fun k => .inl (e (.inl k))) G) (θ : Fin (n + 1) → Fin (0 + 1)) :
    ∃ (X : OpenClosedFamily α β n) (i : _) (j : X.carrier → Y.carrier),
      OpenClosedFamily.IsComposite (W.comap θ) X Y i fun _ => j := by
  obtain ⟨hW', hA⟩ := hW
  have hY := isTurnable_of_open Y
  have hG' : HasAnnuli (turnFamily Y hY) (fun k => .inr (e (.inl k))) G := hG.turn hY
  obtain ⟨i, hi, hig, hiA⟩ := hG'.exists_isEmbedding hA θ
  have hP := isBoundedPart_of_turn (γ := α) (δ := β) <|
    hG'.isBoundedPart (fun k => (hA.src_eq_and_tgt_eq k).1) fun k => (hA.src_eq_and_tgt_eq k).2
  have hs : ∀ {c o : ℕ} {k : Fin c ⊕ Fin o} (z : collar k), ∃ z', turnCollar z' = z := fun z =>
    ⟨turnCollar z, turnCollar_turnCollar z⟩
  obtain ⟨X, j, hj, hr, hin, hout⟩ := hP.exists_family fun b x hx => by
    obtain ⟨y, hy, hy'⟩ := (Y.nonempty_boundary b x).resolve_right fun ⟨k, _⟩ =>
      (OpenClosedFamily.isEmpty_closed κ).elim k
    by_cases hyr : y ∈ hG.rest
    · exact .inl ⟨y, hG'.mem_connectedComponentIn hx hyr hy, hy'⟩
    obtain ⟨k, w, hw, -, e⟩ := hG'.exists_of_notMem_rest hyr
    obtain ⟨z⟩ := nonempty_collar (.inl k : Fin α.numClosed ⊕ Fin α.numOpen)
    refine .inr ⟨k, z, hG'.mem_connectedComponentIn hx (hP.incoming_mem (.inl k) b z) ?_⟩
    refine (connectedComponent_eq hy).ge (((isPreconnected_annulus (by norm_num)).image (G k)
      fun x hx => (hG.isLocalDiffeomorphAt k x hx).contMDiffAt.continuousAt.continuousWithinAt
      ).subset_connectedComponent ⟨w, hw, e⟩ ⟨_, ?_, rfl⟩)
    exact mem_annulus_of_norm_sub (turnCollar z).2.1 (turnCollar z).2.2.le
  refine ⟨X, i, j, hi, hj, fun b z => ?_, fun b y x => ⟨fun hxy => ?_, ?_⟩,
    (OpenClosedFamily.forall_boundary κ).2 fun k b z => ?_, fun k b z => ?_⟩
  · rw [hr, or_iff_not_imp_right]
    intro hz
    obtain ⟨k, x, hx, -, rfl⟩ := hG'.exists_of_notMem_rest hz
    exact ⟨g k x, hig b k x hx⟩
  · rcases hA.mem_range (ExtendedSimplex.map θ b) y with ⟨k, w, hw, rfl⟩ | ⟨k, z, rfl⟩
    · have hw8 : ‖w.1 - !₂[9, 0]‖ < 8 := by
        have hx := hr.le (mem_range_self x)
        rw [← hxy, hig b k w hw] at hx
        exact (hG'.mem_rest_iff hw).1 hx
      let z : collar (.inl k : Fin α.numClosed ⊕ Fin α.numOpen) := ⟨w, hw.1, hw8⟩
      refine ⟨.inl k, turnCollar z, hA.incoming_closed k _ z, hj.1.1.injective b ?_⟩
      refine (hin b (.inl k) _).trans (Eq.trans ?_ ((hig b k w hw).symm.trans hxy))
      rw [turnCollar_turnCollar]
      rfl
    · refine ⟨.inr k, turnCollar z, rfl, hj.1.1.injective b ?_⟩
      refine (hin b (.inr k) _).trans (Eq.trans ?_ ((hiA b _ k z).symm.trans hxy))
      rw [turnCollar_turnCollar]
      rfl
  · rintro ⟨k | k, z, rfl, rfl⟩
    · obtain ⟨z, rfl⟩ := hs z
      refine (congrArg (i b) (hA.incoming_closed k _ z)).trans ((hig b k z.1
        (mem_annulus_of_norm_sub z.2.1 z.2.2.le)).trans (Eq.trans ?_ (hin b (.inl k) _).symm))
      rw [turnCollar_turnCollar]
      rfl
    · obtain ⟨z, rfl⟩ := hs z
      refine (hiA b _ k z).trans (Eq.trans ?_ (hin b (.inr k) _).symm)
      rw [turnCollar_turnCollar]
      rfl
  · obtain ⟨z, rfl⟩ := hs (k := (.inr k : Fin κ.1.numClosed ⊕ Fin κ.1.numOpen)) z
    obtain ⟨k | k, rfl⟩ := e.surjective k
    · exact (hG.eq_openEnd k b z).symm.trans
        ((hig b k _ (dilate_mem_annulus (by norm_num) z)).symm.trans
          (congrArg (i b) (hA.outgoing_closed k _ z).symm))
    · exact (hiA b _ k z).symm.trans (congrArg (i b) (hA.outgoing_open k _ z).symm)
  · exact (congrArg (Y.outgoing k b) (turnCollar_turnCollar z).symm).trans (hout b k z).symm

/-- **Cutting off annuli on both sides.** -/
theorem IsCapped.exists_isComposite {ν : OpenBoundary L} {Z : OpenClosedFamily κ.1 ν.1 n}
    {e' : Fin β.numClosed ⊕ Fin β.numOpen ≃ Fin ν.1.numOpen}
    (hZ : IsCapped Z.toOpen (Sum.elim (fun k => .inl (e (.inl k))) fun k => .inr (e' (.inl k))))
    (h : Z.toOpen.HasRims (range fun k => e' (.inl k))) (hW : IsPrecapping W e g)
    {A : OpenClosedFamily β ν.1 0} {g' : Fin β.numClosed → EuclideanHalfSpace 2 → A.carrier}
    (hA : IsCapping A e' g') (θ : Fin (n + 1) → Fin (0 + 1)) :
    ∃ (X : OpenClosedFamily α β n) (Y : OpenClosedFamily κ.1 β n) (i : _) (j : _) (i' : _) (j' : _),
      OpenClosedFamily.IsComposite (W.comap θ) X Y i j ∧
        OpenClosedFamily.IsComposite Y (A.comap θ) Z i' j' := by
  obtain ⟨G, hG⟩ := hZ.exists_hasAnnuli
  have h₁ : HasAnnuli Z (fun k => .inl (e (.inl k))) fun k => G (.inl k) :=
    hG.comp Sum.inl_injective
  have h₂ : HasAnnuli Z (fun k => .inr (e' (.inl k))) fun k => G (.inr k) :=
    hG.comp Sum.inr_injective
  obtain ⟨Y, i', j', hY, hr, ho⟩ := h₂.exists_isComposite h hA θ
  have hG' : ∃ G', HasAnnuli Y (fun k => .inl (e (.inl k))) G' := by
    refine h₁.exists_lift hY.left (fun k x hx => ?_)
      (fun k b z => (h₁.eq_openEnd k b z).trans (hY.incoming (.inr (e (.inl k))) b _)) ?_
      (fun k x hx j => (OpenClosedFamily.isEmpty_closed κ).elim j) fun k x hx j b z => ?_
    · rw [hr]
      intro hx'
      obtain ⟨k', w, hw, e⟩ := mem_iUnion.1 hx'
      exact Sum.inr_ne_inl (hG.eq_of_eq _ _ w hw.1 x hx e).1
    · rintro k x hx (j | j) hj b z
      · exact fun h => h₁.ne_openEnd k x hx (.inl j)
          (fun ⟨k', hk'⟩ => hj ⟨k', congrArg _ (Sum.inl_injective hk')⟩) b z
          (h.trans (hY.incoming (.inr j) b _).symm)
      · exact fun h => h₁.ne_openEnd k x hx (.inr (e' (.inr j))) (by simp) b z
          (h.trans (ho (.inr j) b z))
    · exact fun e => Sum.inl_ne_inr (hG.eq_of_eq _ _ x hx z.1
        (mem_annulus_of_norm_sub z.2.1 z.2.2.le) (e.trans (ho (.inl j) b z))).1
  obtain ⟨G', hG'⟩ := hG'
  obtain ⟨X, i, j, hX⟩ := hW.exists_isComposite hG' θ
  exact ⟨X, Y, i, _, _, j', hX, hY⟩

end FurtherNotions.CircleCapping

end
