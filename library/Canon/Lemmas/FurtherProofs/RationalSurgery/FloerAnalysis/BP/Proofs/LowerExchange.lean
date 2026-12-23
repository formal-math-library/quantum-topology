/-
A lower circle between two pieces is exchanged for a small circle about a basepoint.
-/
import Canon.Lemmas.FloerAnalysis.BP.FamilyMoves
import Canon.Lemmas.FloerAnalysis.BP.SlideCurves
import Canon.Lemmas.FloerAnalysis.INV.PieceSides
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.INV.Proofs.PieceModelExists

/-!
# The exchange of a lower circle

A lower circle between the piece of `w m` and another piece is carried by moves of diagrams, off
the further points, to the boundary of a given disc in the first piece that holds `w m` and the
further points of this piece.  The plane model of the piece gives the steps, and pushes in the
pieces put the further points where the steps do not reach.

## Main results

* `FloerAnalysis.BP.exists_chain_off_neighbourhood`: a chain of steps misses a neighbourhood of
  the basepoints.
* `FloerAnalysis.BP.exists_plainSteps_exchange`: the exchange.
-/

open Set Function Metric Topology Filter Relation
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open _root_.FloerAnalysis.INV (IsPointedFamily IsFamilyStepOff)

section Chains

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {k d : ℕ}
  {w : Fin k → S} {γ γ' : Fin d → Circle → S}

/-- A step misses a neighbourhood of the basepoints. -/
theorem exists_step_off_neighbourhood (h : IsFamilyStepOff w ∅ γ γ') :
    ∃ N : Set S, IsOpen N ∧ range w ⊆ N ∧ IsFamilyStepOff w N γ γ' := by
  obtain ⟨hγ, hγ', hs⟩ := h
  rw [union_empty] at hs
  rcases hs with ⟨F, hF, h0, h1, ht⟩ | ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdd, hav, hr⟩
  · set T : Set S := ⋃ i, F i '' (Icc (0 : ℝ) 1 ×ˢ univ)
    have hT : IsClosed T := isClosed_iUnion_of_finite fun i =>
      ((isCompact_Icc.prod isCompact_univ).image (hF i).continuous).isClosed
    have hwT : range w ⊆ Tᶜ := fun x hx hxT => by
      obtain ⟨i, ⟨t, u⟩, ⟨hmem, -⟩, rfl⟩ := mem_iUnion.1 hxT
      exact disjoint_left.1 ((ht t hmem).1 i).2 ⟨u, rfl⟩ hx
    refine ⟨Tᶜ, hT.isOpen_compl, hwT, hγ, hγ', Or.inl ⟨F, hF, h0, h1, fun t hmem =>
      ⟨fun i => ⟨((ht t hmem).1 i).1, disjoint_left.2 ?_⟩, (ht t hmem).2⟩⟩⟩
    rintro _ ⟨u, rfl⟩ (hx | hx)
    · exact hwT hx (mem_iUnion.2 ⟨i, (t, u), ⟨hmem, trivial⟩, rfl⟩)
    · exact hx (mem_iUnion.2 ⟨i, (t, u), ⟨hmem, trivial⟩, rfl⟩)
  · set T : Set S := P '' Manifold3.discWithHoles 2
    have hT : IsClosed T := ((Manifold3.isCompact_discWithHoles 2).image_of_continuousOn
      (hP.continuousOn.mono hsub)).isClosed
    exact ⟨Tᶜ, hT.isOpen_compl, hav.symm.subset_compl_right, hγ, hγ', Or.inr ⟨σ, i, j, hij, hl,
      U, P, hU, hsub, hinj, hP, hdd,
      disjoint_union_right.2 ⟨hav, disjoint_compl_right⟩, hr⟩⟩

/-- **A chain of steps misses a neighbourhood of the basepoints.** -/
theorem exists_chain_off_neighbourhood (h : ReflTransGen (IsFamilyStepOff w ∅) γ γ') :
    ∃ N : Set S, IsOpen N ∧ range w ⊆ N ∧ ReflTransGen (IsFamilyStepOff w N) γ γ' := by
  induction h with
  | refl => exact ⟨univ, isOpen_univ, subset_univ _, .refl⟩
  | tail _ hs ih =>
    obtain ⟨N, hN, hwN, hc⟩ := ih
    obtain ⟨N', hN', hwN', hs'⟩ := exists_step_off_neighbourhood hs
    exact ⟨N ∩ N', hN.inter hN', subset_inter hwN hwN', (ReflTransGen.mono
      (fun _ _ => IsFamilyStepOff.mono inter_subset_left) _ _ hc).tail
        (hs'.mono inter_subset_right)⟩

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S]

omit [T2Space S] in
/-- A diffeomorphism that fixes the basepoints carries steps to steps. -/
theorem familyStepOff_map {b b' : Set S} (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (he : ∀ m, e (w m) = w m) (hb : b' ⊆ e '' b) (h : IsFamilyStepOff w b γ γ') :
    IsFamilyStepOff w b' (fun i => e ∘ γ i) fun i => e ∘ γ' i := by
  have hmap : ∀ {c : Fin d → Circle → S}, IsPointedFamily w c →
      IsPointedFamily w fun i => e ∘ c i := fun hc => isPointedFamily_image hc e.toHomeomorph he
    (fun i => (hc.isSmoothEmbedding i).diffeomorph_comp e) fun i => range_comp e _
  have hw : e '' range w = range w := by
    rw [← range_comp]
    exact congrArg range (funext he)
  have hstep : IsFamilyStepOff w (e '' b) (fun i => e ∘ γ i) fun i => e ∘ γ' i :=
    ⟨hmap h.1, hmap h.2.1, h.2.2.imp
      (fun hi => by simpa only [image_union, hw] using MOV.isSmoothCircleIsotopy_map hi e)
      fun hs => by simpa only [image_union, hw] using MOV.isSmoothHandleslide_map hs e⟩
  exact hstep.mono hb

end Chains

/-- An open set of a surface holds an injective family of points over any finite type, off a given
finite set. -/
theorem exists_injective_in_open {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {U F : Set S} (hU : IsOpen U) {p : S}
    (hp : p ∈ U) (hF : F.Finite) (ι : Type*) [Finite ι] :
    ∃ y : ι → S, Injective y ∧ ∀ i, y i ∈ U \ F := by
  obtain ⟨ψ, O, hψ, hO, -, hsub⟩ := exists_disc_within p (hU.mem_nhds hp)
  have hinf : (ψ '' closedBall 0 2 \ F).Infinite :=
    ((infinite_of_mem_nhds (0 : ℂ) (closedBall_mem_nhds _ two_pos)).image
      (hψ.injOn.mono hO)).sdiff hF
  obtain ⟨n, ⟨g⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨fun i => (hinf.natEmbedding _ (g i : ℕ) : S), fun a b h => g.injective (Fin.ext
    ((hinf.natEmbedding _).injective (Subtype.ext h))), fun i => ?_⟩
  obtain ⟨h1, h2⟩ := (hinf.natEmbedding _ (g i : ℕ)).2
  exact ⟨hsub h1, h2⟩

/-- Plane models of pieces, for any number of basepoints. -/
theorem exists_pieceModel_of_add_one {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {g k d : ℕ} (hX : Surface.IsOfType X g 0 0)
    (hd : d + 1 = g + k) {w : Fin k → X} {γ : Fin d → Circle → X} (hγ : IsPointedFamily w γ)
    (j : Fin k) {i : Fin d}
    (hi : (closure (connectedComponentIn (⋃ l, range (γ l))ᶜ (w j)) ∩ range (γ i)).Nonempty) :
    ∃ (N : ℕ) (f : ℂ → X) (idx : ℕ → Fin d), INV.IsPieceModel w γ j N f idx ∧ idx 0 = i := by
  cases k with
  | zero => exact j.elim0
  | succ m => exact INV.exists_pieceModel hX (by omega) hγ j hi

variable {D : PointedDiagram} {Z : Set D.Surface}

/-- The pieces off the lower circles are open. -/
theorem isOpen_lower_piece (D : PointedDiagram) (p : D.Surface) :
    IsOpen (connectedComponentIn (⋃ l, range (D.lower l))ᶜ p) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  exact (isClosed_iUnion_of_finite fun l =>
    (D.isClosed_circles l).1).isOpen_compl.connectedComponentIn

/-- **The further points are moved off the steps.**  Given an open set about the basepoints and,
in the piece of `w m`, a disc about it that holds the further points there, a diffeomorphism that
fixes the basepoints, the lower circles and the circle of the disc carries points of the open set
to all further points. -/
theorem exists_diffeomorph_covering (hZ : IsFurtherPoints D Z) (m : Fin D.k)
    {Θ : ℂ → D.Surface} {O : Set ℂ} (hΘ : IsDisc Θ O) (hO : closedBall (0 : ℂ) 1 ⊆ O)
    (hsub : Θ '' closedBall 0 1 ⊆ connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m))
    (hw : D.w m ∈ Θ '' ball 0 1)
    (hZm : Z ∩ connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m) ⊆ Θ '' ball 0 1)
    {N : Set D.Surface} (hN : IsOpen N) (hwN : range D.w ⊆ N) :
    ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface, Z ∪ range D.w ⊆ e '' N ∧
      (∀ n, e (D.w n) = D.w n) ∧ (∀ x ∈ ⋃ l, range (D.lower l), e x = x) ∧
      ∀ x ∈ Θ '' sphere 0 1, e x = x := by
  classical
  set Γ : Set D.Surface := ⋃ l, range (D.lower l)
  set piece : Fin D.k → Set D.Surface := fun n => connectedComponentIn Γᶜ (D.w n)
  have hmem : ∀ n, D.w n ∈ piece n := fun n =>
    mem_connectedComponentIn fun h => D.w_notMem n (Or.inl h)
  have huniq : ∀ {x n n'}, x ∈ piece n → x ∈ piece n' → n = n' := fun {x n n'} h h' => by
    have hx : x ∉ Γ := connectedComponentIn_subset _ _ h
    obtain ⟨a, -, hu⟩ := D.lower_component x hx
    rw [hu n (by rw [← connectedComponentIn_eq h]; exact hmem n),
      hu n' (by rw [← connectedComponentIn_eq h']; exact hmem n')]
  -- the regions in which the points move
  set reg : Fin D.k → Set D.Surface := fun n => if n = m then Θ '' ball 0 1 else piece n
  have hreg : ∀ n, reg n ⊆ piece n := fun n => by
    by_cases hn : n = m
    · subst hn
      simp only [reg, if_pos rfl]
      exact (image_mono ball_subset_closedBall).trans hsub
    · simp only [reg, if_neg hn, subset_rfl]
  have hrego : ∀ n, IsOpen (reg n) ∧ IsPreconnected (reg n) := fun n => by
    by_cases hn : n = m
    · simp only [reg, if_pos hn]
      exact ⟨hΘ.isOpen_image isOpen_ball (ball_subset_closedBall.trans hO),
        (convex_ball _ _).isPreconnected.image _
          (hΘ.contMDiffOn.continuousOn.mono (ball_subset_closedBall.trans hO))⟩
    · simp only [reg, if_neg hn]
      exact ⟨isOpen_lower_piece D _, isPreconnected_connectedComponentIn⟩
  have hregw : ∀ n, D.w n ∈ reg n := fun n => by
    by_cases hn : n = m
    · simp only [reg, hn, if_true]; exact hw
    · simp only [reg, if_neg hn]; exact hmem n
  have hregZ : ∀ n, Z ∩ piece n ⊆ reg n := fun n x hx => by
    by_cases hn : n = m
    · simp only [reg, if_pos hn]; exact hZm (hn ▸ hx)
    · simp only [reg, if_neg hn]; exact hx.2
  set W : Fin D.k → Set D.Surface := fun n => reg n \ {D.w n}
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hone : ∀ n, ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      Z ∩ piece n ⊆ e '' (W n ∩ N) ∧ ∀ x ∉ W n, e x = x := fun n => by
    have : Finite ↥(Z ∩ piece n) := (hZ.finite.inter_of_left _).to_subtype
    obtain ⟨y, hy, hyW⟩ := exists_injective_in_open ((hrego n).1.inter hN)
      (show D.w n ∈ reg n ∩ N from ⟨hregw n, hwN ⟨n, rfl⟩⟩) (finite_singleton (D.w n))
      ↥(Z ∩ piece n)
    obtain ⟨e, he, hfix, -, -⟩ :=
      Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected (I := 𝓘(ℝ, ℂ))
        (by rw [Complex.finrank_real_complex]; norm_num)
        (W := W n) ((hrego n).1.sdiff (finite_singleton _).isClosed)
        (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hrank (hrego n).1 (hrego n).2
          (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton _))
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hy Subtype.val_injective
        (fun i => ⟨(hyW i).1.1, (hyW i).2⟩) fun i => ⟨hregZ n i.2, fun h =>
          disjoint_left.1 hZ.disjoint i.2.1 (Or.inr ⟨n, (mem_singleton_iff.1 h).symm⟩)⟩
    exact ⟨e, fun x hx => ⟨y ⟨x, hx⟩, ⟨⟨(hyW _).1.1, (hyW _).2⟩, (hyW _).1.2⟩, he ⟨x, hx⟩⟩,
      hfix⟩
  choose e he hefix using hone
  have key : ∀ s : Finset (Fin D.k), ∃ E : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      (∀ n ∈ s, Z ∩ piece n ⊆ E '' (W n ∩ N)) ∧ ∀ x, (∀ n ∈ s, x ∉ W n) → E x = x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Diffeomorph.refl _ _ _, fun n hn => absurd hn (Finset.notMem_empty n),
        fun _ _ => rfl⟩
    | insert a s ha ih =>
      obtain ⟨E, hE, hEfix⟩ := ih
      have hsep : ∀ {x n}, x ∈ piece n → n ≠ a → x ∉ W a := fun hx hn h =>
        hn (huniq hx (hreg a h.1))
      refine ⟨E.trans (e a), fun n hn x hx => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_insert.1 hn with rfl | hn
        · obtain ⟨y, hy, rfl⟩ := he n hx
          refine ⟨y, hy, ?_⟩
          show e n (E y) = e n y
          rw [hEfix y fun n' hn' h => ha (huniq (hreg n hy.1.1) (hreg n' h.1) ▸ hn')]
        · obtain ⟨y, hy, rfl⟩ := hE n hn hx
          refine ⟨y, hy, hefix a _ (hsep hx.2 fun h => ha (h ▸ hn))⟩
      · show e a (E x) = x
        rw [hEfix x fun n hn => hx n (Finset.mem_insert_of_mem hn),
          hefix a x (hx a (Finset.mem_insert_self a s))]
  obtain ⟨E, hE, hEfix⟩ := key Finset.univ
  have hEw : ∀ n, E (D.w n) = D.w n := fun n => hEfix _ fun n' _ h =>
    h.2 (congrArg D.w (huniq (hreg n' h.1) (hmem n)) ▸ rfl)
  refine ⟨E, union_subset (fun x hx => ?_) ?_, hEw, fun x hx => hEfix x fun n _ h =>
    connectedComponentIn_subset _ _ (hreg n h.1) hx, fun x hx => hEfix x fun n _ h => ?_⟩
  · have hxΓ : x ∉ Γ := fun h => disjoint_left.1 hZ.disjoint hx (Or.inl (Or.inl h))
    obtain ⟨n, hn, -⟩ := D.lower_component x hxΓ
    have hxp : x ∈ piece n := by
      show x ∈ connectedComponentIn Γᶜ (D.w n)
      rw [← connectedComponentIn_eq hn]
      exact mem_connectedComponentIn hxΓ
    exact image_mono inter_subset_right (hE n (Finset.mem_univ n) ⟨hx, hxp⟩)
  · rintro _ ⟨n, rfl⟩
    exact ⟨D.w n, hwN ⟨n, rfl⟩, hEw n⟩
  · obtain ⟨z, hz, rfl⟩ := hx
    have hn : n = m := huniq (hreg n h.1) (hsub ⟨z, sphere_subset_closedBall hz, rfl⟩)
    obtain ⟨h1, -⟩ := h
    simp only [reg, if_pos hn] at h1
    obtain ⟨z', hz', he'⟩ := h1
    obtain rfl := hΘ.injOn (hO (ball_subset_closedBall hz')) (hO (sphere_subset_closedBall hz)) he'
    exact (mem_ball.1 hz').ne (mem_sphere.1 hz)

/-- **The exchange of a lower circle.**  If the lower circle `i` lies between the piece of `w m`
and that of `w m'`, then the boundary of a disc in the first piece about `w m` that holds the
further points there can replace it, up to moves off the further points; each piece keeps one
further point if it had one. -/
theorem exists_plainSteps_exchange (hZ : IsFurtherPoints D Z) {i : Fin D.d} {m m' : Fin D.k}
    (hmm : m ≠ m') {x : D.Surface} (hx : x ∈ range (D.lower i))
    (hxm : x ∈ closure (connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m)))
    (hxm' : x ∈ closure (connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m')))
    {Θ : ℂ → D.Surface} {O : Set ℂ} (hΘ : IsDisc Θ O) (hO : closedBall (0 : ℂ) 1 ⊆ O)
    (hsub : Θ '' closedBall 0 1 ⊆ connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m))
    (hw : D.w m ∈ Θ '' ball 0 1)
    (hZm : Z ∩ connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m) ⊆ Θ '' ball 0 1)
    (hcross : ∀ j (s t : Circle), discCircle Θ 0 s = D.upper j t →
      signedArea (HeegaardFloer.velocity (discCircle Θ 0) s)
        (HeegaardFloer.velocity (D.upper j) t) ≠ 0) :
    ∃ hc : IsLowerFamily D (update D.lower i (discCircle Θ 0)),
      Disjoint Z (⋃ l, range (update D.lower i (discCircle Θ 0) l)) ∧
      (HasPointEach D.lower Z → HasPointEach (update D.lower i (discCircle Θ 0)) Z) ∧
      ReflTransGen PlainStep ⟨D, Z⟩ ⟨withLower D _ hc, Z⟩ := by
  set Γ : Set D.Surface := ⋃ l, range (D.lower l)
  set P : Set D.Surface := connectedComponentIn Γᶜ (D.w m)
  have hPo : IsOpen P := isOpen_lower_piece D _
  have hPΓ : P ⊆ Γᶜ := connectedComponentIn_subset _ _
  have hγ := INV.isPointedFamily_lower D
  have hpiece : ∀ {y n}, y ∈ P → y ∈ connectedComponentIn Γᶜ (D.w n) → n = m := fun {y n} h h' =>
    (hγ.component (D.w m) (hγ.notMem m)).unique
      (by
        show D.w n ∈ connectedComponentIn Γᶜ (D.w m)
        rw [connectedComponentIn_eq h, ← connectedComponentIn_eq h']
        exact mem_connectedComponentIn (hγ.notMem n))
      (mem_connectedComponentIn (hγ.notMem m))
  obtain ⟨N₀, f, idx, hmod, rfl⟩ :=
    exists_pieceModel_of_add_one D.isOfType D.d_add_one hγ m ⟨x, hxm, hx⟩
  -- the circle is at one puncture only
  have h0 : ∀ l, 1 ≤ l → l ≤ N₀ → idx l ≠ idx 0 := fun l hl hlN he => by
    have hop := hmod.isOpen_union_range hγ (Nat.zero_le N₀) hlN (by omega) he.symm
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hxm' _ hop (Or.inr hx)
    rcases hy with hy | hy
    · exact hmm (hpiece hy hy').symm
    · exact connectedComponentIn_subset _ _ hy' (mem_iUnion.2 ⟨_, hy⟩)
  obtain ⟨γ', ψ, O', hψ, hO', hψ0, hψsub, hsteps, hrest, hψr⟩ :=
    hmod.exists_slides hγ h0 (U := univ) univ_mem
  obtain ⟨N, hN, hwN, hchain⟩ := exists_chain_off_neighbourhood
    (ReflTransGen.mono (fun _ _ => IsFamilyStepOff.mono (empty_subset _)) _ _ hsteps)
  -- the small disc is carried to the given one
  have hO1 : closedBall (0 : ℂ) 1 ⊆ O' :=
    (closedBall_subset_closedBall one_le_two).trans hO'
  obtain ⟨e₁, -, he₁fix, he₁⟩ := exists_diffeomorph_carrying_disc hPo
    isPreconnected_connectedComponentIn hψ hΘ hO1 hO
    ((image_mono (closedBall_subset_closedBall one_le_two)).trans
      (hψsub.trans inter_subset_right)) hsub
  obtain ⟨e₂, -, he₂fix, he₂⟩ := exists_diffeomorph_push
    (hΘ.isOpen_image isOpen_ball (ball_subset_closedBall.trans hO))
    ((convex_ball (0 : ℂ) 1).isPreconnected.image _
      (hΘ.contMDiffOn.continuousOn.mono (ball_subset_closedBall.trans hO)))
    (mem_image_of_mem Θ (mem_ball_self one_pos)) hw
  have he12w : ∀ n, e₂ (e₁ (D.w n)) = D.w n := fun n => by
    rcases eq_or_ne n m with rfl | hn
    · rw [← hψ0, he₁ 0 (mem_closedBall_self zero_le_one), he₂, hψ0]
    · have hn' : D.w n ∉ P := fun h =>
        hn (hpiece h (mem_connectedComponentIn (hγ.notMem n)))
      rw [he₁fix _ hn', he₂fix _ fun h => hn' (hsub (image_mono ball_subset_closedBall h))]
  have he12Γ : ∀ y ∈ Γ, e₂ (e₁ y) = y := fun y hy => by
    rw [he₁fix y fun h => hPΓ h hy,
      he₂fix y fun h => hPΓ (hsub (image_mono ball_subset_closedBall h)) hy]
  have hwN' : range D.w ⊆ (e₁.trans e₂) '' N := by
    rintro _ ⟨n, rfl⟩
    exact ⟨D.w n, hwN ⟨n, rfl⟩, he12w n⟩
  obtain ⟨e₃, hcov, he₃w, he₃Γ, he₃s⟩ := exists_diffeomorph_covering hZ m hΘ hO hsub hw hZm
    ((e₁.trans e₂).toHomeomorph.isOpenMap N hN) hwN'
  set h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface := (e₁.trans e₂).trans e₃
  have hhw : ∀ n, h (D.w n) = D.w n := fun n => (congrArg e₃ (he12w n)).trans (he₃w n)
  have hhΓ : ∀ y ∈ Γ, h y = y := fun y hy => (congrArg e₃ (he12Γ y hy)).trans (he₃Γ y hy)
  have hhψ : ∀ z ∈ sphere (0 : ℂ) 1, h (ψ z) = Θ z := fun z hz => by
    show e₃ (e₂ (e₁ (ψ z))) = Θ z
    rw [he₁ z (sphere_subset_closedBall hz), he₂fix (Θ z) ?_, he₃s _ (mem_image_of_mem Θ hz)]
    rintro ⟨z', hz', he'⟩
    obtain rfl := hΘ.injOn (hO (ball_subset_closedBall hz')) (hO (sphere_subset_closedBall hz)) he'
    exact (mem_ball.1 hz').ne (mem_sphere.1 hz)
  have hcov' : Z ⊆ h '' N := fun y hy => by
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hcov (Or.inl hy)
    exact ⟨q, hq, rfl⟩
  have hchain' : ReflTransGen (IsFamilyStepOff D.w Z) D.lower fun l => h ∘ γ' l := by
    have : ReflTransGen (IsFamilyStepOff D.w Z) (fun l => h ∘ D.lower l) fun l => h ∘ γ' l :=
      ReflTransGen.lift (p := IsFamilyStepOff D.w Z)
      (fun c : Fin D.d → Circle → D.Surface => fun l => h ∘ c l)
      (fun c c' hs => familyStepOff_map h hhw hcov' hs) _ _ hchain
    rwa [show (fun l => h ∘ D.lower l) = D.lower from funext fun l => funext fun u =>
      hhΓ _ (mem_iUnion.2 ⟨l, u, rfl⟩)] at this
  -- the final circles
  set c : Fin D.d → Circle → D.Surface := update D.lower (idx 0) (discCircle Θ 0)
  have hcr : ∀ l, range (c l) = range (h ∘ γ' l) := fun l => by
    rcases eq_or_ne l (idx 0) with rfl | hl
    · simp only [c, update_self, range_discCircle, range_comp, hψr, image_image]
      exact (EqOn.image_eq hhψ).symm
    · simp only [c, update_of_ne hl, range_comp, hrest l hl]
      exact ((EqOn.image_eq fun y hy => hhΓ y (mem_iUnion.2 ⟨l, hy⟩)).trans (image_id _)).symm
  have hp' : IsPointedFamily D.w fun l => h ∘ γ' l := by
    rcases ReflTransGen.cases_tail hchain' with he | ⟨c₀, -, hs⟩
    · exact he ▸ hγ
    · exact hs.2.1
  have hcemb : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c l) := fun l => by
    rcases eq_or_ne l (idx 0) with rfl | hl
    · simp only [c, update_self]
      exact hΘ.isSmoothEmbedding_discCircle (sphere_subset_closedBall.trans hO)
    · simp only [c, update_of_ne hl]
      exact D.lower_isSmoothEmbedding l
  have hU : ⋃ l, range (c l) = ⋃ l, range (h ∘ γ' l) := iUnion_congr hcr
  have hcp : IsPointedFamily D.w c :=
    ⟨hcemb, fun l l' hne => by simpa only [hcr] using hp'.disjoint hne,
      fun n hn => hp'.notMem n (hU ▸ hn), fun p hp => by
        rw [hU] at hp ⊢
        exact hp'.component p hp⟩
  have hZc : Disjoint Z (⋃ l, range (c l)) := disjoint_left.2 fun y hy hyc => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hyc
    rcases eq_or_ne l (idx 0) with rfl | hne
    · simp only [c, update_self, range_discCircle] at hl
      obtain ⟨z, hz, rfl⟩ := hl
      obtain ⟨z', hz', he'⟩ := hZm ⟨hy, hsub (mem_image_of_mem Θ (sphere_subset_closedBall hz))⟩
      obtain rfl :=
        hΘ.injOn (hO (ball_subset_closedBall hz')) (hO (sphere_subset_closedBall hz)) he'
      exact (mem_ball.1 hz').ne (mem_sphere.1 hz)
    · simp only [c, update_of_ne hne] at hl
      exact disjoint_left.1 hZ.disjoint hy (Or.inl (Or.inl (mem_iUnion.2 ⟨l, hl⟩)))
  have hc : IsLowerFamily D c := by
    refine ⟨hcp.isSmoothEmbedding, hcp.disjoint, fun l j s t hst => ?_, hcp.notMem, hcp.component⟩
    rcases eq_or_ne l (idx 0) with rfl | hl
    · simp only [c, update_self] at hst ⊢
      rw [← signedArea_eq_im]
      exact hcross j s t hst
    · simp only [c, update_of_ne hl] at hst ⊢
      exact D.transverse l j s t hst
  refine ⟨hc, hZc, fun hZ1 q hq => ?_, exists_plainSteps_of_familySteps hZ ?_ hc⟩
  · -- every further point stays with the basepoint of its piece
    set C : Fin D.k → Set D.Surface := fun n => connectedComponentIn (⋃ l, range (c l))ᶜ (D.w n)
    have huC : ∀ {y a n}, y ∈ C a → y ∈ C n → a = n := fun {y a n} ha hn =>
      (hcp.component y (connectedComponentIn_subset _ _ ha)).unique
        (by rw [← connectedComponentIn_eq ha]; exact mem_connectedComponentIn (hcp.notMem a))
        (by rw [← connectedComponentIn_eq hn]; exact mem_connectedComponentIn (hcp.notMem n))
    have hown : ∀ y ∈ Z, ∀ a, y ∈ connectedComponentIn Γᶜ (D.w a) → y ∈ C a := fun y hy a hya => by
      rcases eq_or_ne a m with rfl | ha
      · refine ((convex_ball (0 : ℂ) 1).isPreconnected.image _ (hΘ.contMDiffOn.continuousOn.mono
          (ball_subset_closedBall.trans hO))).subset_connectedComponentIn hw ?_ (hZm ⟨hy, hya⟩)
        rintro _ ⟨z, hz, rfl⟩ hzc
        obtain ⟨l, hl⟩ := mem_iUnion.1 hzc
        rcases eq_or_ne l (idx 0) with rfl | hne
        · simp only [c, update_self, range_discCircle] at hl
          obtain ⟨z', hz', he'⟩ := hl
          obtain rfl := hΘ.injOn (hO (sphere_subset_closedBall hz'))
            (hO (ball_subset_closedBall hz)) he'
          exact (mem_ball.1 hz).ne (mem_sphere.1 hz')
        · simp only [c, update_of_ne hne] at hl
          exact hPΓ (hsub (image_mono ball_subset_closedBall ⟨z, hz, rfl⟩))
            (mem_iUnion.2 ⟨l, hl⟩)
      · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hγ.notMem a)) (fun u hu huc => ?_) hya
        obtain ⟨l, hl⟩ := mem_iUnion.1 huc
        rcases eq_or_ne l (idx 0) with rfl | hne
        · simp only [c, update_self, range_discCircle] at hl
          exact ha (hpiece (hsub (image_mono sphere_subset_closedBall hl)) hu)
        · simp only [c, update_of_ne hne] at hl
          exact connectedComponentIn_subset _ _ hu (mem_iUnion.2 ⟨l, hl⟩)
    obtain ⟨n, hn, -⟩ := hcp.component q hq
    obtain ⟨y, ⟨hy, hyn⟩, hyu⟩ := hZ1 (D.w n) (hγ.notMem n)
    have hCq : connectedComponentIn (⋃ l, range (c l))ᶜ q = C n := connectedComponentIn_eq hn
    refine ⟨y, ⟨hy, hCq ▸ hown y hy n hyn⟩, fun y' hy' => ?_⟩
    rw [hCq] at hy'
    have hy'Γ : y' ∉ Γ := fun h => disjoint_left.1 hZ.disjoint hy'.1 (Or.inl (Or.inl h))
    obtain ⟨a, ha, -⟩ := D.lower_component y' hy'Γ
    have hy'a : y' ∈ connectedComponentIn Γᶜ (D.w a) := by
      rw [← connectedComponentIn_eq ha]
      exact mem_connectedComponentIn hy'Γ
    obtain rfl := huC (hown y' hy'.1 a hy'a) hy'.2
    exact hyu y' ⟨hy'.1, hy'a⟩
  · -- the last family is replaced by one with the same circles
    refine hchain'.tail ⟨hp', hcp, Or.inl ⟨fun l q => c l q.2,
      fun l => (hcemb l).contMDiff.comp contMDiff_snd, congrArg range (funext hcr), rfl,
      fun _ _ => ⟨fun l => ⟨hcemb l, ?_⟩, hcp.disjoint⟩⟩⟩
    exact disjoint_left.2 fun _ hx hm => hm.elim
      (fun ⟨n, hn⟩ => hcp.notMem n (hn ▸ mem_iUnion.2 ⟨l, hx⟩))
      fun hm => disjoint_left.1 hZc hm (mem_iUnion.2 ⟨l, hx⟩)

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
