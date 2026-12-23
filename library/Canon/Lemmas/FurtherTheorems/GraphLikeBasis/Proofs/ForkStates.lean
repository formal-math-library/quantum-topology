/-
States at a fork next to the rim of a planar handlebody.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CollaredGraph
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ContractionStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkRim
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PushedCurves

/-!
# States at a fork

* `FurtherTheorems.GraphLikeBasis.isForkState_of_isTangleState`: a state of a graph whose strands run
  straight through the first two edges of a fork is a state off its fork disc.
* `FurtherTheorems.GraphLikeBasis.IsForkState.exists_isTangleState`: a state off a fork disc which
  follows the collar near the rim is a state of the graph with the two edges along the collar.
-/

open scoped Manifold ContDiff Topology
open Set Function TemperleyLiebB BordismB WRT Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The components of finitely many parallel segments. -/
theorem connectedComponentIn_prod_of_finite {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] {A : Set X} {T : Set Y} (hA : IsPreconnected A) (hT : T.Finite) {q : X × Y}
    (hq : q ∈ A ×ˢ T) : connectedComponentIn (A ×ˢ T) q = A ×ˢ {q.2} := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have h1 := isPreconnected_connectedComponentIn.image (f := Prod.snd)
      (s := connectedComponentIn (A ×ˢ T) q) continuous_snd.continuousOn
    have h2 : (Prod.snd '' connectedComponentIn (A ×ˢ T) q).Subsingleton :=
      not_nontrivial_iff.1 fun h => h1.infinite_of_nontrivial h (hT.subset (by
        rintro _ ⟨y, hy, rfl⟩
        exact (connectedComponentIn_subset _ _ hy).2))
    exact ⟨(connectedComponentIn_subset _ _ hx).1, h2 ⟨x, hx, rfl⟩
      ⟨q, mem_connectedComponentIn hq, rfl⟩⟩
  · exact (hA.prod isPreconnected_singleton).subset_connectedComponentIn ⟨hq.1, rfl⟩
      (prod_mono_right (singleton_subset_iff.2 hq.2))

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {nV nE : ℕ} {G G' : StripGraph F nV nE} {h₁ h₂ h₃ : Fin nE × Bool} {σ : Fin nE → ℕ}
  {D : ∀ e, Diagram (σ e) (σ e)} {B C : Set F} {ρ : F → ℝ} {c : ℝ → F}

/-- Sets that run straight through a strip along the centres of its cable. -/
theorem exists_connectedComponentIn_of_straight {e : Fin nE}
    (hC : C ∩ edgeStrip G e = G.strip e '' (Icc 0 1 ×ˢ range (cableCentre (σ e)))) :
    (∀ b, C ∩ stripEnd G (e, b) = range (G.endPoint σ e b)) ∧
      ∀ x ∈ C ∩ edgeStrip G e, ∃ a, connectedComponentIn (C ∩ edgeStrip G e) x ∩
        range (G.diagramPoint σ e) = {G.diagramPoint σ e a, G.diagramPoint σ e (Sum.swap a)} := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ range (cableCentre (σ e)) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono_right (range_subset_iff.2 fun k => Ioo_subset_Icc_self (cableCentre_mem_Ioo k))
  have hinj : InjOn (G.strip e) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun q hq q' hq' h =>
    (G.strip_injective e e q hq q' hq' h).2
  have hmem : ∀ (b : Bool) k, ((if b then 1 else 0, cableCentre (σ e) k) : ℝ × ℝ) ∈
      Icc (0 : ℝ) 1 ×ˢ range (cableCentre (σ e)) := fun b k => ⟨by cases b <;> simp, k, rfl⟩
  refine ⟨fun b => ?_, fun x hx => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, s, hs, rfl⟩
      obtain ⟨q, ⟨hq, k, hk⟩, he⟩ := hC.subset ⟨hx, mem_image_of_mem _ (end_mem b hs)⟩
      have h1 := hinj (hsub ⟨hq, k, hk⟩) (end_mem b hs) he
      exact ⟨k, by rw [StripGraph.endPoint, hk, h1]⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨(hC.superset (mem_image_of_mem _ (hmem b k))).1, _,
        Ioo_subset_Icc_self (cableCentre_mem_Ioo k), rfl⟩
  · rw [hC] at hx ⊢
    obtain ⟨q, hq, rfl⟩ := hx
    rw [← image_connectedComponentIn_of_isCompact (isCompact_Icc.prod isCompact_Icc)
      (G.contMDiffOn_strip e).continuousOn hinj hsub hq,
      connectedComponentIn_prod_of_finite isPreconnected_Icc (finite_range _) hq]
    obtain ⟨hq1, k, hk⟩ := hq
    refine ⟨Sum.inl k, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨⟨p, ⟨hp, hpk⟩, he⟩, a, rfl⟩
      have key : ∀ b j, G.strip e p = G.endPoint σ e b j →
          G.endPoint σ e b j = G.endPoint σ e b k := fun b j h => by
        have h1 : p.2 = cableCentre (σ e) j :=
          congrArg Prod.snd (hinj (hsub ⟨hp, k, hk.trans hpk.symm⟩) (hsub (hmem b j)) h)
        rw [StripGraph.endPoint, StripGraph.endPoint, ← h1, hk, ← hpk]
      rcases a with j | j
      exacts [Or.inl (key false j he), Or.inr (key true j he)]
    · have h1 : ∀ b, G.endPoint σ e b k ∈ G.strip e '' (Icc 0 1 ×ˢ {q.2}) := fun b =>
        mem_image_of_mem _ ⟨(hmem b k).1, hk⟩
      exact pair_subset ⟨h1 false, Sum.inl k, rfl⟩ ⟨h1 true, Sum.inr k, rfl⟩

/-- Curves are continued by the strands that run straight through a strip. -/
theorem JoinsApart.union_strip {ι : Type*} [DecidableEq ι] [Finite ι] {K : Set F} {e : ι → Fin nE}
    {u : ι → Bool} (hA : JoinsApart (C ∩ K) fun i => range (G.endPoint σ (e i) (u i)))
    (hC : G.IsTangleState σ D C) (he : Injective e) {i₀ : ι} (hD : D (e i₀) = Diagram.id _)
    (hK : IsClosed K) (hKe : K ∩ edgeStrip G (e i₀) = stripEnd G (e i₀, u i₀))
    (hu : ∀ i, range (G.endPoint σ (e i) (u i)) ⊆ K) :
    JoinsApart (C ∩ (K ∪ edgeStrip G (e i₀)))
      fun i => range (G.endPoint σ (e i) (update u i₀ (!u i₀) i)) := by
  have h1 := hA.union (i₀ := i₀) hK (isCompact_strip G (e i₀)).isClosed
    (finite_iUnion fun _ => finite_range _) hu (fun i hi => disjoint_left.2 ?_)
    (by rw [← hC.2.1, inter_assoc, hKe]) (finite_range (G.endPoint σ (e i₀) !u i₀))
    (disjoint_left.2 ?_) fun x hx => ?_
  · convert h1 using 1
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp
    · simp [hi]
  · rintro _ ⟨j, rfl⟩ ⟨j', hj⟩
    exact hi (he (Prod.ext_iff.1 ((G.endPoint_eq_iff σ).1 hj).1).1.symm)
  · rintro _ ⟨j, rfl⟩ hj
    obtain ⟨s, hs, h2⟩ := hKe.subset ⟨hj, G.endPoint_mem_strip _ _ _ _⟩
    have h3 := (eq_of_strip_end_eq G (h := (e i₀, u i₀)) (h' := (e i₀, !u i₀)) hs
      (Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo j)) h2).1
    simpa using congrArg Prod.snd h3
  · obtain ⟨j, hj⟩ := exists_endPoint_of_id hC hD hx (u i₀)
    exact ⟨_, ⟨j, rfl⟩, _, ⟨j, rfl⟩, hj⟩

omit [T2Space F] in
/-- The half-edges at a trivalent vertex, in order. -/
theorem mem_halfEdges_iff_exists {v : Fin nV} (hv : G.halfEdges v = {h₁, h₂, h₃})
    (h : Fin nE × Bool) : h ∈ G.halfEdges v ↔ ∃ i, ![h₃, h₁, h₂] i = h := by
  rw [hv]
  simp [Fin.exists_fin_succ, eq_comm, or_comm, or_left_comm]

omit [T2Space F] in
/-- The points at a trivalent vertex are those of its three half-edges. -/
theorem vertexPoints_eq_iUnion_three {v : Fin nV} (hv : G.halfEdges v = {h₁, h₂, h₃}) :
    G.vertexPoints σ v =
      ⋃ i, range (G.endPoint σ (![h₃, h₁, h₂] i).1 (![h₃, h₁, h₂] i).2) := by
  refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
  · rintro _ ⟨h, hh, j, rfl⟩
    obtain ⟨i, rfl⟩ := (mem_halfEdges_iff_exists hv h).1 hh
    exact mem_iUnion.2 ⟨i, j, rfl⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨_, (mem_halfEdges_iff_exists hv _).2 ⟨i, rfl⟩, j, rfl⟩

omit [T2Space F] in
/-- The three edges of a fork are different. -/
theorem IsFork.injective_fst (hf : IsFork G h₁ h₂ h₃) :
    Injective fun i => (![h₃, h₁, h₂] i).1 := fun i j h => by
  have h12 := hf.fst_ne.1
  have h13 := hf.fst_ne.2.1
  have h23 := hf.symm.fst_ne.2.1
  fin_cases i <;> fin_cases j <;> first | rfl | simp_all

/-- At a fork on whose first two edges the strands run straight through, the pieces of a state join
points of different edges. -/
theorem IsFork.joinsApart (hf : IsFork G h₁ h₂ h₃) (hC : G.IsTangleState σ D C)
    (hD₁ : D h₁.1 = Diagram.id _) (hD₂ : D h₂.1 = Diagram.id _) :
    JoinsApart (C ∩ (G.disc (G.ends h₃.1 h₃.2) ∪ edgeStrip G h₁.1 ∪ edgeStrip G h₂.1))
      ![range (G.endPoint σ h₃.1 h₃.2), range (G.endPoint σ h₁.1 !h₁.2),
        range (G.endPoint σ h₂.1 !h₂.2)] := by
  set v := G.ends h₃.1 h₃.2 with hv
  let w : Fin 3 → Fin nE × Bool := ![h₃, h₁, h₂]
  have hw : ∀ h, h ∈ G.halfEdges v ↔ ∃ i, w i = h := mem_halfEdges_iff_exists hf.eq
  have hA : JoinsApart (C ∩ G.disc v) fun i => range (G.endPoint σ (w i).1 (w i).2) :=
    fun x hx => by
      obtain ⟨h, hh, h', hh', hne, j, j', hj⟩ := hC.2.2.2 v (by rw [hv, hf.card]; norm_num) x hx
      obtain ⟨i, rfl⟩ := (hw h).1 hh
      obtain ⟨i', rfl⟩ := (hw h').1 hh'
      exact ⟨i, i', fun e => hne (by rw [e]), _, ⟨j, rfl⟩, _, ⟨j', rfl⟩,
        by rw [← vertexPoints_eq_iUnion_three hf.eq, hj]⟩
  have hS : ∀ i, range (G.endPoint σ (w i).1 (w i).2) ⊆ G.disc v := by
    rintro i _ ⟨j, rfl⟩
    have h1 := G.strip_end_mem_disc (w i).1 (w i).2 (Ioo_subset_Icc_self (cableCentre_mem_Ioo j))
    rwa [(Finset.mem_filter.1 ((hw _).2 ⟨i, rfl⟩)).2] at h1
  have hK : ∀ {h : Fin nE × Bool}, G.ends h.1 h.2 = v → G.ends h.1 h.2 ≠ G.ends h.1 (!h.2) →
      G.disc v ∩ edgeStrip G h.1 = stripEnd G h := fun {h} hh hne => by
    rw [inter_comm, ← hh]
    exact strip_inter_disc_ends G hne
  have h1 := hA.union_strip (i₀ := 1) hC hf.injective_fst hD₁ (isCompact_disc G v).isClosed
    (hK hf.ends_left hf.fst_ne.2.2) hS
  have h2 := h1.union_strip (i₀ := 2) hC hf.injective_fst hD₂
    ((isCompact_disc G v).isClosed.union (isCompact_strip G _).isClosed) (by
      rw [update_of_ne (by decide), union_inter_distrib_right]
      show _ ∪ edgeStrip G h₁.1 ∩ edgeStrip G h₂.1 = _
      rw [(disjoint_strip_strip G hf.fst_ne.1).inter_eq, union_empty]
      exact hK hf.ends_right hf.symm.fst_ne.2.2) fun i => by
        by_cases hh : i = 1
        · subst hh
          exact (range_subset_iff.2 fun j => G.endPoint_mem_strip _ _ _ _).trans subset_union_right
        · rw [update_of_ne hh]
          exact (hS i).trans subset_union_left
  refine (congrArg (JoinsApart _) (funext fun i => ?_)).mpr h2
  fin_cases i <;> rfl

omit [T2Space F] in
variable (G h₁ h₂ h₃) in
/-- The surface of a graph is made up of the pieces of a fork and the rest. -/
theorem pointSurface_subset_offFork : G.pointSurface ⊆
    G.disc (G.ends h₃.1 h₃.2) ∪ edgeStrip G h₁.1 ∪ edgeStrip G h₂.1 ∪ offFork G h₁ h₂ h₃ := by
  rintro x (hx | hx)
  · obtain ⟨w, hw, hx⟩ := mem_iUnion₂.1 hx
    by_cases h : w = G.ends h₃.1 h₃.2
    · exact Or.inl (Or.inl (Or.inl (h ▸ hx)))
    · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨w, ⟨hw, h⟩, hx⟩))
  · obtain ⟨e, hx⟩ := mem_iUnion.1 hx
    by_cases h : e = h₁.1
    · exact Or.inl (Or.inl (Or.inr (h ▸ hx)))
    by_cases h' : e = h₂.1
    · exact Or.inl (Or.inr (h' ▸ hx))
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨e, ⟨h, h'⟩, hx⟩))

/-- **A state whose strands run straight through the first two edges of a fork** is a state off the
fork disc. -/
theorem isForkState_of_isTangleState (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃)
    (hC : G.IsTangleState σ D C) (hD₁ : D h₁.1 = Diagram.id _) (hD₂ : D h₂.1 = Diagram.id _) :
    IsForkState G h₁ h₂ h₃ B σ D C where
  subset := hC.1.trans subset_union_left
  gate h _ _ := hC.2.1 h.1 h.2
  strip e _ _ := hC.2.2.1 e
  disc v hv _ := hC.2.2.2 v hv
  join := by
    convert hf.joinsApart hC hD₁ hD₂ using 1
    refine Subset.antisymm (fun x hx => ⟨hx.1, ?_⟩) (inter_subset_inter_right _
      (union_subset (union_subset hB.vertex hB.left) hB.right))
    exact (pointSurface_subset_offFork G h₁ h₂ h₃ (hC.1 hx.1)).elim id fun h =>
      Or.inl (Or.inl (stripEnd_subset_disc G h₃ ((hB.inter_offFork hf).subset ⟨hx.2, h⟩)))

/-- The middles of the strands of a cable are symmetric. -/
theorem sign_mul_mem_range_cableCentre {s : ℝ} (hs : s = 1 ∨ s = -1) {n : ℕ} {t : ℝ} :
    s * t ∈ range (cableCentre n) ↔ t ∈ range (cableCentre n) := by
  have key : ∀ t, t ∈ range (cableCentre n) → s * t ∈ range (cableCentre n) := by
    rintro _ ⟨k, rfl⟩
    exact (exists_sign_mul_cableCentre hs rfl k).imp fun _ h => h.symm
  refine ⟨fun h => ?_, key t⟩
  have h1 := key _ h
  rwa [← mul_assoc, show s * s = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul] at h1

variable {S E : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {ε δ : ℝ} {β : ℝ → ℝ} {f : F → F} {i₁ i₂ : Fin P.count}
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}

omit [T2Space F] in
/-- In a strip of the collar, curves which follow the collar run straight. -/
theorem IsFlatPresentation.inter_edgeStrip_eq (hκ : IsFlatPresentation G o point P H κ)
    (hv : IsVertical H κ ε C) (hδ : 0 < δ) (hδε : δ < ε) {h : Fin nE × Bool} {i : Fin P.count}
    (hC : C ∩ stripEnd G (h.1, !h.2) = range (G.endPoint σ h.1 !h.2))
    (hs : G'.strip h.1 = collarStrip H κ P δ i ∘ turnStrip (!h.2))
    (hh : (G.halfEdges (G.ends h.1 !h.2)).card = 1)
    (hi : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
      (G.strip h.1 (if !h.2 then 1 else 0, 0), 0)) :
    C ∩ edgeStrip G' h.1 = G'.strip h.1 '' (Icc 0 1 ×ˢ range (cableCentre (σ h.1))) := by
  obtain ⟨s, hs', h1⟩ := hκ.exists_sign (h := (h.1, !h.2))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩) hi
  have key : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      G'.strip h.1 q ∈ C ↔ q.2 ∈ range (cableCentre (σ h.1)) := fun q hq => by
    have h2 := h1 q.2 hq.2
    have h3 := turnStrip_mem (!h.2) hq
    have h4 := hv (P.interval i q.2) (congrArg Prod.snd h2) (δ * (turnStrip (!h.2) q).1)
      ⟨mul_nonneg hδ.le h3.1.1, (mul_le_of_le_one_right hδ.le h3.1.2).trans_lt hδε⟩
    rw [show shadow H κ 0 (P.interval i q.2) = _ from congrArg Prod.fst h2] at h4
    rw [hs, ← sign_mul_mem_range_cableCentre hs']
    refine h4.trans ⟨fun h5 => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := hC.subset ⟨h5, _, sign_mul_mem hs' hq.2, rfl⟩
      exact ⟨k, (eq_of_strip_end_eq G (h := (h.1, !h.2)) (h' := (h.1, !h.2))
        (Ioo_subset_Icc_self (cableCentre_mem_Ioo k)) (sign_mul_mem hs' hq.2) hk).2⟩
    · rintro ⟨k, hk⟩
      rw [← hk]
      exact (hC.superset ⟨k, rfl⟩).1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hx, q, hq, rfl⟩
    exact ⟨q, ⟨hq.1, (key q hq).1 hx⟩, rfl⟩
  · rintro _ ⟨q, ⟨hq, k, hk⟩, rfl⟩
    have h1 : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hq, hk ▸ Ioo_subset_Icc_self (cableCentre_mem_Ioo k)⟩
    exact ⟨(key q h1).2 ⟨k, hk⟩, q, h1, rfl⟩

omit [T2Space F] in
/-- The push moves the ends of the cables on the rim to those at the vertex. -/
theorem IsRimPush.image_range_endPoint (hp : IsRimPush H κ ρ ε δ β f)
    (hκ : IsFlatPresentation G o point P H κ) {h : Fin nE × Bool} {i : Fin P.count}
    (hs : G'.strip h.1 = collarStrip H κ P δ i ∘ turnStrip (!h.2))
    (hh : (G.halfEdges (G.ends h.1 !h.2)).card = 1)
    (hi : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
      (G.strip h.1 (if !h.2 then 1 else 0, 0), 0)) :
    f '' range (G.endPoint σ h.1 !h.2) = range (G'.endPoint σ h.1 h.2) := by
  obtain ⟨s, hs', h1⟩ := hκ.exists_sign (h := (h.1, !h.2))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩) hi
  have key : ∀ k l, s * cableCentre (σ h.1) k = cableCentre (σ h.1) l →
      f (G.endPoint σ h.1 (!h.2) l) = G'.endPoint σ h.1 h.2 k := fun k l hkl => by
    have h2 := h1 _ (Ioo_subset_Icc_self (cableCentre_mem_Ioo k))
    have h3 := hp.apply_shadow _ (congrArg Prod.snd h2) 0 ⟨le_rfl, hp.pos.trans hp.depth_lt⟩
    rw [show shadow H κ 0 (P.interval i (cableCentre (σ h.1) k)) = _ from congrArg Prod.fst h2,
      hkl, hp.zero] at h3
    rw [StripGraph.endPoint, h3, StripGraph.endPoint, hs, comp_apply, turnStrip_end]
    simp [collarStrip, productEnd]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := exists_sign_mul_cableCentre hs' rfl l
    exact ⟨k, (key k l (by
      rw [← hk, ← mul_assoc, show s * s = 1 by rcases hs' with rfl | rfl <;> norm_num,
        one_mul])).symm⟩
  · rintro _ ⟨k, rfl⟩
    obtain ⟨l, hl⟩ := exists_sign_mul_cableCentre hs' rfl k
    exact ⟨_, ⟨l, rfl⟩, key k l hl⟩

section

variable (hκ : IsFlatPresentation G o point P H κ)
  (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
    (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
  (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
    (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0))
  (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃) (hp : IsRimPush H κ ρ ε δ β f)
  (hG : IsCollaredGraph G h₁ h₂ h₃ H κ P δ i₁ i₂ (f '' B) G') (hv : IsVertical H κ ε C)
  (hnot : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, ∀ r' ∈ Ico 0 ε, shadow H κ r y ∈ B →
    shadow H κ r' y ∉ offFork G h₁ h₂ h₃)

include hκ hi₁ hi₂ hB hf hp hG hv hnot

omit [T2Space F] in
/-- The curves lie in the graph with the edges along the collar. -/
theorem subset_pointSurface_of_isVertical (hC : C ⊆ G.pointSurface ∪ B)
    (hrim : ∀ y ∈ levelZero H κ, shadow H κ 0 y ∈ C → ∃ i, y ∈ P.interval i '' Icc (-1) 1) :
    C ⊆ G'.pointSurface := by
  intro x hx
  have hε := hp.pos.trans hp.depth_lt
  have hhe : ∀ w, G'.halfEdges w = G.halfEdges w := fun w => by
    rw [StripGraph.halfEdges, StripGraph.halfEdges, hG.ends]
  have hsub : ∀ x ∈ C, x ∈ B ∨ x ∈ offFork G h₁ h₂ h₃ := fun x hx =>
    (hC hx).elim (fun h => (pointSurface_subset_offFork G h₁ h₂ h₃ h).imp_left fun h =>
      union_subset (union_subset hB.vertex hB.left) hB.right h) Or.inl
  -- a line of the collar which meets the curves in the disc does so down to the rim
  have hline : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, shadow H κ r y ∈ C → shadow H κ r y ∈ B →
      ∀ r' ∈ Ico 0 ε, shadow H κ r' y ∈ C ∧ shadow H κ r' y ∈ B := fun y hy r hr h h' r' hr' => by
    have h1 := (hv y hy r' hr').2 ((hv y hy r hr).1 h)
    exact ⟨h1, (hsub _ h1).resolve_right (hnot y hy r hr r' hr' h')⟩
  have hBG : f '' B ⊆ G'.pointSurface := fun x hx => Or.inl (mem_iUnion₂.2
    ⟨G.ends h₃.1 h₃.2, by rw [hhe, hf.card]; norm_num, hG.vertex.symm ▸ hx⟩)
  rcases hsub x hx with h | h | h
  · by_cases h1 : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, shadow H κ r y ≠ x
    · exact hBG ⟨x, h, hp.apply_eq_self x (hB.nonneg x h) h1⟩
    push Not at h1
    obtain ⟨y, hy, r, hr, rfl⟩ := h1
    rcases le_or_gt δ r with hδr | hrδ
    · obtain ⟨r', hr', h1⟩ := intermediate_value_Icc hε.le hp.continuous.continuousOn
        ⟨hp.zero.trans_le hδr, hr.2.le.trans_eq (hp.eq_self ε le_rfl).symm⟩
      have h2 : r' ∈ Ico 0 ε := ⟨hr'.1, lt_of_le_of_ne hr'.2 fun h2 => hr.2.ne (by
        rw [← h1, h2, hp.eq_self ε le_rfl])⟩
      exact hBG ⟨_, (hline y hy r hr hx h r' h2).2, h1 ▸ hp.apply_shadow y hy r' h2⟩
    -- the points above the new rim are on the strips of the collar
    have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have h1 := hline y hy r hr hx h 0 ⟨le_rfl, hε⟩
    obtain ⟨i, t, ht, rfl⟩ := hrim y hy h1.1
    obtain ⟨l, hl, -, s, hs, h2⟩ := hκ.ends i
    have key : ∀ (h' : Fin nE × Bool) (i' : Fin P.count),
        G'.strip h'.1 = collarStrip H κ P δ i' ∘ turnStrip (!h'.2) →
        G.ends h'.1 h'.2 = G.ends h₃.1 h₃.2 →
        κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i' 0)) =
          (G.strip h'.1 (if !h'.2 then 1 else 0, 0), 0) →
        l.1 = h'.1 → shadow H κ r (P.interval i t) ∈ G'.pointSurface := by
      intro h' i' hs' hh hi' h3
      have h4 : l.2 = !h'.2 := (Bool.eq_or_eq_not l.2 h'.2).resolve_left fun h4 => by
        have h5 := (Finset.mem_filter.1 hl).2
        rw [h3, h4, hh, hf.card] at h5
        norm_num at h5
      have h5 := h2 0 hz
      rw [mul_zero, h3, h4, ← hi'] at h5
      obtain rfl := (P.interval_injective _ _ 0 hz 0 hz (congrArg Prod.snd
        (H.toBordismB.injective_outCollar (hκ.injective h5)))).1
      refine Or.inr (mem_iUnion.2 ⟨h'.1, turnStrip (!h'.2) (r / δ, t), turnStrip_mem _
        ⟨⟨div_nonneg hr.1 hp.pos.le, (div_le_one hp.pos).2 hrδ.le⟩, ht⟩, ?_⟩)
      rw [hs', comp_apply, turnStrip_turnStrip]
      show shadow H κ (δ * (r / δ)) _ = _
      rw [mul_div_cancel₀ _ hp.pos.ne']
    by_cases h3 : l.1 = h₁.1
    · exact key h₁ i₁ hG.left hf.ends_left hi₁ h3
    by_cases h4 : l.1 = h₂.1
    · exact key h₂ i₂ hG.right hf.ends_right hi₂ h4
    · exact (hnot _ hy 0 ⟨le_rfl, hε⟩ 0 ⟨le_rfl, hε⟩ h1.2 (Or.inr (mem_iUnion₂.2 ⟨l.1, ⟨h3, h4⟩,
        stripEnd_subset G l ⟨s * t, sign_mul_mem hs ht, (congrArg Prod.fst (h2 t ht)).symm⟩⟩))).elim
  · obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 h
    exact Or.inl (mem_iUnion₂.2 ⟨w, by rw [hhe]; exact hw.1, by rwa [hG.disc w hw.1 hw.2]⟩)
  · obtain ⟨e, he, h⟩ := mem_iUnion₂.1 h
    exact Or.inr (mem_iUnion.2 ⟨e, by rwa [hG.strip e he.1 he.2]⟩)

/-- In the new disc of the vertex the curves join points of different edges. -/
theorem IsForkState.joinsApart_image (hC : IsForkState G h₁ h₂ h₃ B σ D C) :
    JoinsApart (C ∩ f '' B) fun i =>
      range (G'.endPoint σ (![h₃, h₁, h₂] i).1 (![h₃, h₁, h₂] i).2) := by
  have h₃C := hC.gate h₃ hf.ne.2.1.symm hf.ne.2.2.symm
  have hS : ∀ i : Fin 3, ![range (G.endPoint σ h₃.1 h₃.2), range (G.endPoint σ h₁.1 !h₁.2),
      range (G.endPoint σ h₂.1 !h₂.2)] i ⊆ B := fun i => by
    fin_cases i
    · exact (h₃C.symm.subset.trans inter_subset_right).trans
        ((stripEnd_subset_disc G h₃).trans hB.vertex)
    · exact (range_subset_iff.2 fun k => G.endPoint_mem_strip _ _ _ _).trans hB.left
    · exact (range_subset_iff.2 fun k => G.endPoint_mem_strip _ _ _ _).trans hB.right
  have h1 := hC.join.image hB.isCompact (hp.continuousOn.mono hB.nonneg)
    (hp.injOn.mono hB.nonneg) inter_subset_right hS
  rw [hp.image_inter_of_isVertical hv hB.nonneg] at h1
  refine (congrArg (JoinsApart _) (funext fun i => ?_)).mp h1
  fin_cases i
  · show f '' range (G.endPoint σ h₃.1 h₃.2) = range (G'.endPoint σ h₃.1 h₃.2)
    have h2 := hG.strip h₃.1 hf.fst_ne.2.1.symm hf.symm.fst_ne.2.1.symm
    rw [← range_comp]
    refine congrArg range (funext fun k => ?_)
    rw [comp_apply, StripGraph.endPoint, StripGraph.endPoint, h2]
    refine hp.apply_eq_self _ (hB.nonneg _ (hS 0 ⟨k, rfl⟩)) fun y hy r hr h => ?_
    have h3 := (hB.inter_offFork hf).superset (h₃C.superset ⟨k, rfl⟩).2
    rw [StripGraph.endPoint, ← h] at h3
    exact hnot y hy r hr r hr h3.1 h3.2
  · exact hp.image_range_endPoint hκ hG.left hf.left hi₁
  · exact hp.image_range_endPoint hκ hG.right hf.right hi₂

end

/-- **A state off a fork disc which follows the collar near the rim** is a state of the graph with
the two edges of the fork along the collar. -/
theorem IsForkState.exists_isTangleState (hκ : IsFlatPresentation G o point P H κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
      (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
    (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
      (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0))
    (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃)
    (hC : IsForkState G h₁ h₂ h₃ B σ D C) (hD₁ : D h₁.1 = Diagram.id _)
    (hD₂ : D h₂.1 = Diagram.id _) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hv : IsVertical H κ ε₁ C)
    (hrim : ∀ y ∈ levelZero H κ, shadow H κ 0 y ∈ C → ∃ i, y ∈ P.interval i '' Icc (-1) 1) :
    ∃ ε₀ > 0, ∀ ε δ β f G', ε < ε₀ → IsRimPush H κ ρ ε δ β f →
      IsCollaredGraph G h₁ h₂ h₃ H κ P δ i₁ i₂ (f '' B) G' → G'.IsTangleState σ D C := by
  obtain ⟨η, hη, hnot⟩ := hB.exists_shadow_notMem hf hκ hρ hr h0
  refine ⟨min ε₁ η, lt_min hε₁ hη, fun ε δ β f G' hε hp hG => ?_⟩
  have hle : ∀ {r}, r ∈ Ico 0 ε → r ∈ Ico 0 ε₁ ∧ r ∈ Ico 0 η := fun hr =>
    ⟨⟨hr.1, hr.2.trans (hε.trans_le (min_le_left _ _))⟩,
      hr.1, hr.2.trans (hε.trans_le (min_le_right _ _))⟩
  replace hv : IsVertical H κ ε C := fun y hy r hr => hv y hy r (hle hr).1
  replace hnot : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, ∀ r' ∈ Ico 0 ε, shadow H κ r y ∈ B →
      shadow H κ r' y ∉ offFork G h₁ h₂ h₃ := fun y hy r hr r' hr' =>
    hnot y hy r (hle hr).2 r' (hle hr').2
  have hgate : ∀ {h}, (h = h₁ ∨ h = h₂) → C ∩ stripEnd G (h.1, !h.2) =
      range (G.endPoint σ h.1 !h.2) := by
    rintro h (rfl | rfl)
    · exact hC.gate _ (fun h1 => by simpa using congrArg Prod.snd h1)
        fun h1 => hf.fst_ne.1 (Prod.ext_iff.1 h1).1
    · exact hC.gate _ (fun h1 => hf.fst_ne.1 (Prod.ext_iff.1 h1).1.symm)
        fun h1 => by simpa using congrArg Prod.snd h1
  have hstrip : ∀ e, (e ≠ h₁.1 ∧ e ≠ h₂.1 ∧ G'.strip e = G.strip e) ∨ D e = Diagram.id _ ∧
      C ∩ edgeStrip G' e = G'.strip e '' (Icc 0 1 ×ˢ range (cableCentre (σ e))) := fun e => by
    by_cases h : e = h₁.1
    · subst h
      exact Or.inr ⟨hD₁, hκ.inter_edgeStrip_eq hv hp.pos hp.depth_lt (hgate (Or.inl rfl)) hG.left
        hf.left hi₁⟩
    by_cases h' : e = h₂.1
    · subst h'
      exact Or.inr ⟨hD₂, hκ.inter_edgeStrip_eq hv hp.pos hp.depth_lt (hgate (Or.inr rfl)) hG.right
        hf.right hi₂⟩
    · exact Or.inl ⟨h, h', hG.strip e h h'⟩
  have hhe : ∀ w, G'.halfEdges w = G.halfEdges w := fun w => by
    rw [StripGraph.halfEdges, StripGraph.halfEdges, hG.ends]
  have hend : ∀ {e}, G'.strip e = G.strip e → ∀ b, G'.endPoint σ e b = G.endPoint σ e b :=
    fun h b => by
      funext k
      rw [StripGraph.endPoint, h, StripGraph.endPoint]
  refine ⟨subset_pointSurface_of_isVertical hκ hi₁ hi₂ hB hf hp hG hv hnot hC.subset hrim,
    fun e b => ?_, fun e x hx => ?_, fun w hw x hx => ?_⟩
  · obtain ⟨h, h', hs⟩ | ⟨-, h⟩ := hstrip e
    · rw [hs, hend hs]
      exact hC.gate (e, b) (fun h1 => h (congrArg Prod.fst h1)) fun h1 => h' (congrArg Prod.fst h1)
    · exact (exists_connectedComponentIn_of_straight h).1 b
  · obtain ⟨h, h', hs⟩ | ⟨hD, h⟩ := hstrip e
    · have h1 : G'.diagramPoint σ e = G.diagramPoint σ e := by
        rw [StripGraph.diagramPoint, hend hs, hend hs]
        rfl
      rw [hs] at hx ⊢
      rw [h1]
      exact hC.strip e h h' x hx
    · rw [hD]
      exact (exists_connectedComponentIn_of_straight h).2 x hx
  by_cases h : w = G.ends h₃.1 h₃.2
  · subst h
    have hG₃ : G'.halfEdges (G.ends h₃.1 h₃.2) = {h₁, h₂, h₃} := (hhe _).trans hf.eq
    rw [hG.vertex] at hx ⊢
    obtain ⟨i, j, hij, _, ⟨k, rfl⟩, _, ⟨k', rfl⟩, h2⟩ :=
      hC.joinsApart_image hκ hi₁ hi₂ hB hf hp hG hv hnot x hx
    exact ⟨_, (mem_halfEdges_iff_exists hG₃ _).2 ⟨i, rfl⟩, _,
      (mem_halfEdges_iff_exists hG₃ _).2 ⟨j, rfl⟩, fun e => hij (hf.injective_fst
        (congrArg Prod.fst e)), k, k', by rw [vertexPoints_eq_iUnion_three hG₃, h2]⟩
  · rw [hhe] at hw ⊢
    have h1 : ∀ l ∈ G.halfEdges w, G'.endPoint σ l.1 l.2 = G.endPoint σ l.1 l.2 := fun l hl => by
      have h2 : ∀ h' : Fin nE × Bool, G.ends h'.1 h'.2 = G.ends h₃.1 h₃.2 →
          (G.halfEdges (G.ends h'.1 !h'.2)).card = 1 → l.1 ≠ h'.1 := fun h' h3 h4 h5 => by
        have h6 := (Finset.mem_filter.1 hl).2
        rcases Bool.eq_or_eq_not l.2 h'.2 with h7 | h7
        · exact h (by rw [← h6, h5, h7, h3])
        · exact hw (by rw [← h6, h5, h7, h4])
      exact hend (hG.strip l.1 (h2 h₁ hf.ends_left hf.left) (h2 h₂ hf.ends_right hf.right)) l.2
    have h2 : G'.vertexPoints σ w = G.vertexPoints σ w := by
      ext z
      simp only [StripGraph.vertexPoints, hhe]
      exact exists_congr fun l => and_congr_right fun hl => by rw [h1 l hl]
    rw [hG.disc w hw h] at hx ⊢
    rw [h2]
    obtain ⟨l, hl, l', hl', hne, k, k', hk⟩ := hC.disc w hw h x hx
    exact ⟨l, hl, l', hl', hne, k, k', by rw [hk, h1 l hl, h1 l' hl']⟩

end FurtherTheorems.GraphLikeBasis
