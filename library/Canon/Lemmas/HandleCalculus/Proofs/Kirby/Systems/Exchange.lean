/-
Every exchange from a single one.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Carry
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Chain
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Faces
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Nested

/-!
# Exchanges

Let a group of diffeomorphisms hold the isotopies and whatever permutes the spheres of a family
with a ball picture, and exchange one sphere for one sphere with two faces on a side.  Then it
holds every swap and every exchange of one sphere: with more faces on the side, one face is added
at a time, the step between two nested spheres being the given exchange.

## Main results

* `HandleCalculus.Calculus.exists_mem_exchange_of_single`
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff
open Canon (SphereThree)

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {k : ℕ}
  {o : Canon.ManifoldOrientation (𝓡 3) N} {G : Set (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)}
  {c : Fin k → S2 × ℝ → N} {ι : N → SphereThree} {e : Fin k × Bool → E3 → SphereThree}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The image under a composite. -/
private theorem image_trans (g g' : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (S : Set N) :
    g.trans g' '' S = g' '' (g '' S) := by
  rw [Diffeomorph.coe_trans, image_comp]

omit [CompactSpace N] in
/-- Spheres with the same faces on their sides are carried to one another keeping the family. -/
private theorem exists_adjust (hc : IsSphereFamily c) (hι : IsBallPicture o c ι e)
    (hkeep : ∀ g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      Canon.IsOrientationPreserving o o g → PermutesSpheres c g → g ∈ G)
    {cY cX : S2 × ℝ → N} (hY : IsSphereChart cY) (hX : IsSphereChart cX)
    (hdY : ∀ l, Disjoint (core cY) (core (c l))) (hdX : ∀ l, Disjoint (core cX) (core (c l)))
    {J : Set (Fin k × Bool)} (hJ : J.Nonempty) (hJc : Jᶜ.Nonempty) (hsY : HasSide c (core cY) J)
    (hsX : HasSide c (core cX) J) :
    ∃ g ∈ G, g '' core cY = core cX ∧ ∀ l, g '' core (c l) = core (c l) := by
  have hid : facePerm (Equiv.refl (Fin k)) (fun _ => false) '' J = J := by
    rw [show facePerm (Equiv.refl (Fin k)) (fun _ => false) = id from
      funext fun q => Prod.ext rfl (Bool.xor_false _), image_id]
  obtain ⟨g, hg, hgc, hgX⟩ := exists_carry hc hι (Equiv.refl _) (fun _ => false) hY hX hdY hdX hJ
    hJc hsY (hid.symm ▸ hsX)
  exact ⟨g, hkeep g hg fun l => ⟨l, hgc l⟩, hgX, hgc⟩

omit [CompactSpace N] in
/-- **One face more.** The step of the induction. -/
private theorem exists_step (hG : IsMoveGroup o G) (hc : IsSphereFamily c)
    (hι : IsBallPicture o c ι e)
    (hkeep : ∀ g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      Canon.IsOrientationPreserving o o g → PermutesSpheres c g → g ∈ G)
    (hsingle : ∃ (cA : S2 × ℝ → N) (i j : Fin k),
      i ≠ j ∧ IsSphereChart cA ∧ (∀ l, Disjoint (core cA) (core (c l))) ∧
      HasSide c (core cA) {(i, true), (j, true)} ∧
      ∃ g ∈ G, g '' core (c i) = core cA ∧ ∀ l, l ≠ i → g '' core (c l) = core (c l))
    {i : Fin k} {b : Bool} {J : Set (Fin k × Bool)} {p : Fin k × Bool} (hp : p ∉ J)
    (hib : (i, b) ∈ J) (hib' : (i, !b) ∉ J) (hpi : p.1 ≠ i)
    (hJ : ∀ cY : S2 × ℝ → N, IsSphereChart cY → (∀ l, Disjoint (core cY) (core (c l))) →
      HasSide c (core cY) J →
      ∃ g ∈ G, g '' core (c i) = core cY ∧ ∀ l, l ≠ i → g '' core (c l) = core (c l)) :
    ∃ cX : S2 × ℝ → N, IsSphereChart cX ∧ (∀ l, Disjoint (core cX) (core (c l))) ∧
      HasSide c (core cX) (insert p J) ∧
      ∃ g ∈ G, g '' core (c i) = core cX ∧ ∀ l, l ≠ i → g '' core (c l) = core (c l) := by
  classical
  obtain ⟨cY, cX, U', V', U, V, hY, hX, hdY, hdX, hcY, hcX, hU'U, hYU, hYU', hYV'⟩ :=
    exists_nested hc hι hp
  obtain ⟨g₁, hg₁, hg₁i, hg₁l⟩ := hJ cY hY hdY hcY.hasSide
  refine ⟨cX, hX, hdX, hcX.hasSide, ?_⟩
  set X := core cX
  set Y := core cY
  have hXY : Disjoint X Y := disjoint_left.2 fun x hx hy => hcX.left_subset (hYU hy) (Or.inl hx)
  -- the two regions between and beside the nested spheres
  set A := U ∩ V'
  set B := U' ∪ V ∪ core (c i)
  have hAB : Disjoint A B := disjoint_left.2 fun x hx hx' => by
    rcases hx' with (h | h) | h
    · exact disjoint_left.1 hcY.disjoint h hx.2
    · exact disjoint_left.1 hcX.disjoint hx.1 h
    · exact hcX.left_subset hx.1 (Or.inr (mem_iUnion.2 ⟨i, h⟩))
  have hBo : IsOpen B := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    rcases hx with (h | h) | h
    · exact mem_of_superset (hcY.isOpen_left.mem_nhds h) fun y hy => Or.inl (Or.inl hy)
    · exact mem_of_superset (hcX.isOpen_right.mem_nhds h) fun y hy => Or.inl (Or.inr hy)
    · refine hc.union_core_mem_nhds (U := U' ∪ V) (fun b' => ?_) h
      by_cases hb : b' = b
      · obtain ⟨δ, hδ, hδb⟩ := hcY.exists_band hc hY.isCompact_core.isClosed hdY (q := (i, b'))
          (hb ▸ hib)
        exact ⟨δ, hδ, fun v t ht => Or.inl (hδb v t ht)⟩
      · obtain ⟨δ, hδ, hδb⟩ := hcX.symm.exists_band hc hX.isCompact_core.isClosed hdX
          (q := (i, b')) (by
            rw [Bool.eq_not.2 hb]
            rintro (h' | h')
            · exact hpi (congrArg Prod.fst h'.symm)
            · exact hib' h')
        exact ⟨δ, hδ, fun v t ht => Or.inr (hδb v t ht)⟩
  set S := X ∪ Y ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l)
  have hS : A ∪ B = Sᶜ := by
    refine Subset.antisymm (fun x hx hS => ?_) fun x hx => ?_
    · have hU : ∀ {x}, x ∈ U → x ∉ X ∧ x ∉ ⋃ l, core (c l) := fun h => not_or.1 (hcX.left_subset h)
      have hother : x ∈ (⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l)) → x ∈ ⋃ l, core (c l) :=
        fun h => by obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 h; exact mem_iUnion.2 ⟨l, hl⟩
      rcases hx with ⟨hxU, hxV'⟩ | (hxU' | hxV) | hxi
      · rcases hS with (h | h) | h
        exacts [(hU hxU).1 h, hcY.symm.left_subset hxV' (Or.inl h), (hU hxU).2 (hother h)]
      · rcases hS with (h | h) | h
        exacts [(hU (hU'U hxU')).1 h, hcY.left_subset hxU' (Or.inl h),
          (hU (hU'U hxU')).2 (hother h)]
      · rcases hS with (h | h) | h
        exacts [hcX.symm.left_subset hxV (Or.inl h), disjoint_left.1 hcX.disjoint (hYU h) hxV,
          hcX.symm.left_subset hxV (Or.inr (hother h))]
      · rcases hS with (h | h) | h
        · exact disjoint_left.1 (hdX i) h hxi
        · exact disjoint_left.1 (hdY i) h hxi
        · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 h
          exact disjoint_left.1 (hc.disjoint_core hl) hxl hxi
    · simp only [S, mem_compl_iff, mem_union, not_or] at hx
      by_cases hxi : x ∈ core (c i)
      · exact Or.inr (Or.inr hxi)
      have hxc : x ∉ ⋃ l, core (c l) := fun h => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact hx.2 (mem_biUnion (show l ∈ ({i}ᶜ : Set (Fin k)) from fun hli => hxi (hli ▸ hl)) hl)
      rcases hcX.union_eq.symm.subset (show x ∈ (X ∪ ⋃ l, core (c l))ᶜ from
        fun h => h.elim hx.1.1 hxc) with h | h
      · rcases hcY.union_eq.symm.subset (show x ∈ (Y ∪ ⋃ l, core (c l))ᶜ from
          fun h => h.elim hx.1.2 hxc) with h' | h'
        exacts [Or.inr (Or.inl (Or.inl h')), Or.inl ⟨h, h'⟩]
      · exact Or.inr (Or.inl (Or.inr h))
  -- the sphere which the first exchange carries to the outer one
  set cZ := g₁.symm ∘ cX
  have hZ : IsSphereChart cZ := hX.comp_diffeomorph g₁.symm
  have hcoreZ : core cZ = g₁.symm '' X := by
    simp only [core, cZ, X, ← range_comp]; rfl
  have hback : ∀ T, g₁ ⁻¹' T = g₁.symm '' T := fun T => (Diffeomorph.image_eq_preimage_symm
    g₁.symm T).symm
  have hpre : g₁ ⁻¹' S = core cZ ∪ ⋃ l, core (c l) := by
    have h1 : g₁ ⁻¹' Y = core (c i) := by rw [← hg₁i]; exact g₁.injective.preimage_image _
    have h2 : g₁ ⁻¹' (⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l)) =
        ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l) := by
      simp only [preimage_iUnion]
      refine iUnion₂_congr fun l hl => ?_
      conv_lhs => rw [← hg₁l l hl]
      exact g₁.injective.preimage_image _
    rw [preimage_union, preimage_union, h1, h2, hback, ← hcoreZ, union_assoc]
    congr 1
    ext x
    simp only [mem_union, mem_iUnion, mem_compl_iff, mem_singleton_iff, exists_prop]
    exact ⟨fun h => h.elim (fun h => ⟨i, h⟩) fun ⟨l, _, h⟩ => ⟨l, h⟩,
      fun ⟨l, h⟩ => if hl : l = i then Or.inl (hl ▸ h) else Or.inr ⟨l, hl, h⟩⟩
  have hdZ : ∀ l, Disjoint (core cZ) (core (c l)) := fun l => disjoint_left.2 fun x hx hxl => by
    rw [hcoreZ] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' : y ∈ g₁ '' core (c l) := ⟨_, hxl, g₁.apply_symm_apply y⟩
    by_cases hl : l = i
    · exact disjoint_left.1 hXY hy (by rw [hl, hg₁i] at hy'; exact hy')
    · exact disjoint_left.1 (hdX l) hy (hg₁l l hl ▸ hy')
  set JZ : Set (Fin k × Bool) := {q | FaceIn c q (g₁ ⁻¹' A)}
  have hcut : IsCut c (core cZ) JZ (g₁ ⁻¹' A) (g₁ ⁻¹' B) := by
    refine ⟨(hcX.isOpen_left.inter hcY.isOpen_right).preimage g₁.continuous,
      hBo.preimage g₁.continuous, hAB.preimage g₁, by rw [← preimage_union, hS, preimage_compl,
        hpre], fun q hq => hq, fun q hq => ?_⟩
    obtain ⟨δ, hδ, -, hband⟩ := hc.exists_side_band hZ.isCompact_core.isClosed hdZ
      ((hcX.isOpen_left.inter hcY.isOpen_right).preimage g₁.continuous)
      (hBo.preimage g₁.continuous) (hAB.preimage g₁)
      (by rw [← preimage_union, hS, preimage_compl, hpre]) q
    exact faceIn_of_band hδ (hband.resolve_left fun h => hq (faceIn_of_band hδ h))
  have hcl : ∀ {T x}, g₁ x ∈ closure T → x ∈ closure (g₁ ⁻¹' T) := fun {T x} h => by
    rw [show closure (g₁ ⁻¹' T) = g₁ ⁻¹' closure T from (g₁.toHomeomorph.preimage_closure T).symm]
    exact h
  have hadh : ∀ l, l = i ∨ l = p.1 →
      core (c l) ⊆ closure (g₁ ⁻¹' A) ∧ core (c l) ⊆ closure (g₁ ⁻¹' B) := by
    intro l hl
    suffices h : ∀ y ∈ g₁ '' core (c l), y ∈ closure A ∧ y ∈ closure B from
      ⟨fun x hx => hcl (h _ (mem_image_of_mem _ hx)).1,
        fun x hx => hcl (h _ (mem_image_of_mem _ hx)).2⟩
    rcases hl with rfl | rfl
    · rw [hg₁i]
      exact fun y hy => ⟨hcX.isOpen_left.inter_closure ⟨hYU hy, hYV' hy⟩,
        closure_mono (subset_union_left.trans subset_union_left) (hYU' hy)⟩
    · rw [hg₁l _ hpi]
      have hpA : FaceIn c p A := fun v =>
        (hcX.faceIn_left p (mem_insert p J) v).and (hcY.faceIn_right p hp v)
      have hnotp : ((p.1, !p.2) : Fin k × Bool) ≠ p := fun h =>
        Bool.not_ne_self p.2 (congrArg Prod.snd h)
      have hpB : FaceIn c (p.1, !p.2) B := by
        by_cases h : (p.1, !p.2) ∈ J
        · exact fun v => (hcY.faceIn_left _ h v).mono fun t ht => Or.inl (Or.inl ht)
        · exact fun v => (hcX.faceIn_right _ (fun h' => h'.elim hnotp h) v).mono
            fun t ht => Or.inl (Or.inr ht)
      exact fun y hy => ⟨hpA.core_subset_closure hc hy, hpB.core_subset_closure hc hy⟩
  obtain ⟨b₁, hb₁, hb₁'⟩ := hcut.exists_one_face hc hZ.isCompact_core.isClosed hdZ
    (hadh i (Or.inl rfl)).1 (hadh i (Or.inl rfl)).2
  obtain ⟨b₂, hb₂, hb₂'⟩ := hcut.exists_one_face hc hZ.isCompact_core.isClosed hdZ
    (hadh p.1 (Or.inr rfl)).1 (hadh p.1 (Or.inr rfl)).2
  have hnone : ∀ l, l ≠ i → l ≠ p.1 → ∀ b', (l, b') ∉ JZ := fun l hli hlp b' hmem => by
    obtain ⟨v⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    have hx : g₁ (c l (v, 0)) ∈ core (c l) := hg₁l l hli ▸ mem_image_of_mem _ (mem_core _ v)
    have hnhd : B ∪ core (c l) ∈ 𝓝 (g₁ (c l (v, 0))) := by
      refine hc.union_core_mem_nhds (fun b'' => ?_) hx
      by_cases h : (l, b'') ∈ J
      · obtain ⟨δ, hδ, hδb⟩ := hcY.exists_band hc hY.isCompact_core.isClosed hdY h
        exact ⟨δ, hδ, fun v t ht => Or.inl (Or.inl (hδb v t ht))⟩
      · obtain ⟨δ, hδ, hδb⟩ := hcX.symm.exists_band hc hX.isCompact_core.isClosed hdX
          (q := (l, b'')) (fun h' => h'.elim (fun he => hlp (congrArg Prod.fst he)) h)
        exact ⟨δ, hδ, fun v t ht => Or.inl (Or.inr (hδb v t ht))⟩
    have hclA : c l (v, 0) ∈ closure (g₁ ⁻¹' A) :=
      (show FaceIn c (l, b') (g₁ ⁻¹' A) from hmem).core_subset_closure hc (mem_core _ v)
    rw [show closure (g₁ ⁻¹' A) = g₁ ⁻¹' closure A from
      (g₁.toHomeomorph.preimage_closure A).symm] at hclA
    obtain ⟨y, hy, hyA⟩ := mem_closure_iff_nhds.1 hclA _ hnhd
    rcases hy with hy | hy
    · exact disjoint_left.1 hAB hyA hy
    · exact hcX.left_subset hyA.1 (Or.inr (mem_iUnion.2 ⟨l, hy⟩))
  have hJZ : JZ = {(i, b₁), (p.1, b₂)} := by
    ext ⟨l, b'⟩
    constructor
    · intro hmem
      by_cases hli : l = i
      · subst hli
        exact Or.inl (Prod.ext rfl (not_not.1 fun h => hb₁' (Bool.eq_not.2 h ▸ hmem)))
      by_cases hlp : l = p.1
      · subst hlp
        exact Or.inr (Prod.ext rfl (not_not.1 fun h => hb₂' (Bool.eq_not.2 h ▸ hmem)))
      · exact absurd hmem (hnone l hli hlp b')
    · rintro (h | h)
      · exact h ▸ hb₁
      · exact (mem_singleton_iff.1 h) ▸ hb₂
  -- the given exchange, carried there
  obtain ⟨cA, i₀, j₀, hij, hA, hdA, hsA, gA, hgA, hgAi, hgAl⟩ := hsingle
  set s : Equiv.Perm (Fin k) :=
    (Equiv.swap i₀ i).trans (Equiv.swap (Equiv.swap i₀ i j₀) p.1)
  have hsi : s i₀ = i := by
    have h1 : Equiv.swap i₀ i j₀ ≠ i := fun h =>
      hij ((Equiv.swap i₀ i).injective ((Equiv.swap_apply_left i₀ i).trans h.symm))
    simp only [s, Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne h1.symm hpi.symm
  have hsj : s j₀ = p.1 := by simp [s]
  set σ : Fin k → Bool := fun l => if l = i₀ then !b₁ else !b₂
  have himg : facePerm s σ '' {(i₀, true), (j₀, true)} = JZ := by
    rw [image_pair, hJZ]
    simp [facePerm, σ, hsi, hsj, Ne.symm hij]
  obtain ⟨ψ, hψ, hψc, hψA⟩ := exists_carry hc hι s σ hA hZ hdA hdZ
    (insert_nonempty _ _) ⟨(i₀, false), by simp⟩ hsA (himg ▸ hcut.hasSide)
  have hψG : ψ ∈ G := hkeep ψ hψ fun l => ⟨_, hψc l⟩
  have hψs : ∀ l, ψ.symm '' core (c (s l)) = core (c l) := fun l => by
    rw [← hψc, ← image_trans, Diffeomorph.self_trans_symm]
    exact image_id _
  refine ⟨((ψ.symm.trans gA).trans ψ).trans g₁,
    hG.trans _ (hG.trans _ (hG.trans _ (hG.symm _ hψG) _ hgA) _ hψG) _ hg₁, ?_, fun l hl => ?_⟩
  · rw [image_trans, image_trans, image_trans, ← hsi, hψs, hgAi, hψA, hcoreZ, ← image_trans,
      Diffeomorph.symm_trans_self]
    exact image_id _
  · have hl' : s.symm l ≠ i₀ := fun h => hl (by rw [← hsi, ← h, s.apply_symm_apply])
    conv_lhs => rw [image_trans, image_trans, image_trans, ← s.apply_symm_apply l, hψs, hgAl _ hl',
      hψc, s.apply_symm_apply, hg₁l l hl]

/-- A sphere with one face of `i` alone on a side is an exchange for `i`. -/
private theorem exists_exchange_of_hasSide (hG : IsMoveGroup o G) (hc : IsSphereFamily c)
    (hι : IsBallPicture o c ι e)
    (hkeep : ∀ g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      Canon.IsOrientationPreserving o o g → PermutesSpheres c g → g ∈ G)
    (hsingle : 2 ≤ k → ∃ (cA : S2 × ℝ → N) (i j : Fin k),
      i ≠ j ∧ IsSphereChart cA ∧ (∀ l, Disjoint (core cA) (core (c l))) ∧
      HasSide c (core cA) {(i, true), (j, true)} ∧
      ∃ g ∈ G, g '' core (c i) = core cA ∧ ∀ l, l ≠ i → g '' core (c l) = core (c l))
    {i : Fin k} {b : Bool} {J : Set (Fin k × Bool)} (hib : (i, b) ∈ J) (hib' : (i, !b) ∉ J)
    {cX : S2 × ℝ → N} (hX : IsSphereChart cX) (hd : ∀ l, Disjoint (core cX) (core (c l)))
    (hs : HasSide c (core cX) J) :
    ∃ g ∈ G, g '' core (c i) = core cX ∧ ∀ l, l ≠ i → g '' core (c l) = core (c l) := by
  induction hn : J.ncard using Nat.strong_induction_on generalizing J cX with
  | _ n ih =>
    suffices h : ∃ cY : S2 × ℝ → N, IsSphereChart cY ∧ (∀ l, Disjoint (core cY) (core (c l))) ∧
        HasSide c (core cY) J ∧
        ∃ g ∈ G, g '' core (c i) = core cY ∧ ∀ l, l ≠ i → g '' core (c l) = core (c l) by
      obtain ⟨cY, hY, hdY, hsY, g, hg, hgi, hgl⟩ := h
      obtain ⟨φ, hφ, hφX, hφl⟩ := exists_adjust hc hι hkeep hY hX hdY hd ⟨_, hib⟩ ⟨_, hib'⟩ hsY hs
      exact ⟨g.trans φ, hG.trans _ hg _ hφ, by rw [image_trans, hgi, hφX],
        fun l hl => by rw [image_trans, hgl l hl, hφl]⟩
    by_cases hone : J = {(i, b)}
    · obtain ⟨cY, hY, hdY, hsY, h, hh, hhi, hhl⟩ := exists_level_hasSide hc i b
      exact ⟨cY, hY, hdY, hone ▸ hsY, h, hG.of_isotopic h hh, hhi, hhl⟩
    obtain ⟨p, hpJ, hpne⟩ : ∃ p ∈ J, p ≠ (i, b) := by
      by_contra hcon
      exact hone (eq_singleton_iff_unique_mem.2 ⟨hib, fun q hq =>
        not_not.1 fun h => hcon ⟨q, hq, h⟩⟩)
    have hpi : p.1 ≠ i := fun h => by
      have hb : p.2 = !b := Bool.eq_not.2 fun hb => hpne (Prod.ext h hb)
      exact hib' ((Prod.ext h hb : p = (i, !b)) ▸ hpJ)
    have hk : 2 ≤ k := by
      have h1 := i.isLt
      have h2 := p.1.isLt
      have h3 : (p.1 : ℕ) ≠ i := fun h => hpi (Fin.ext h)
      omega
    have hib₀ : (i, b) ∈ J \ {p} := ⟨hib, Ne.symm hpne⟩
    have hib₀' : (i, !b) ∉ J \ {p} := fun h => hib' h.1
    obtain ⟨cY, hY, hdY, hsY, hg⟩ := exists_step hG hc hι hkeep (hsingle hk) (J := J \ {p}) (p := p)
      (fun h => h.2 rfl) hib₀ hib₀' hpi fun cY hY hdY hsY =>
        ih _ (hn ▸ ncard_sdiff_singleton_lt_of_mem hpJ) hib₀ hib₀' hY hdY hsY rfl
    rw [insert_sdiff_singleton, insert_eq_of_mem hpJ] at hsY
    exact ⟨cY, hY, hdY, hsY, hg⟩

/-- **Every exchange from a single one.** A group with the isotopies and the permutations of the
spheres, and one exchange with two faces on a side, holds every swap and every exchange. -/
theorem exists_mem_exchange_of_single (hG : IsMoveGroup o G) (hc : IsSphereFamily c)
    (hι : IsBallPicture o c ι e)
    (hkeep : ∀ g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      Canon.IsOrientationPreserving o o g → PermutesSpheres c g → g ∈ G)
    (hsingle : 2 ≤ k → ∃ (cA : S2 × ℝ → N) (i j : Fin k),
      i ≠ j ∧ IsSphereChart cA ∧ (∀ l, Disjoint (core cA) (core (c l))) ∧
      HasSide c (core cA) {(i, true), (j, true)} ∧
      ∃ g ∈ G, g '' core (c i) = core cA ∧ ∀ l, l ≠ i → g '' core (c l) = core (c l)) :
    (∀ i j : Fin k, ∃ g ∈ G, ∀ l, g '' core (c l) = core (c (Equiv.swap i j l))) ∧
    ∀ (i : Fin k) (cX : S2 × ℝ → N), IsSphereChart cX →
      (∀ l, Disjoint (core cX) (core (c l))) →
      IsPreconnected (core cX ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l))ᶜ →
      ∃ g ∈ G, g '' core (c i) = core cX ∧ ∀ l, l ≠ i → g '' core (c l) = core (c l) := by
  refine ⟨fun i j => ?_, fun i cX hX hd hcon => ?_⟩
  · obtain ⟨g, hg, hgc⟩ := exists_realise hc hι hc hι (Equiv.swap i j) fun _ => false
    exact ⟨g, hkeep g hg fun l => ⟨_, hgc l⟩, hgc⟩
  obtain ⟨P, Q, J, b, -, -, -, -, hcut, -, -, hb, hb'⟩ :=
    exists_cut_of_isPreconnected hc hι hX hd hcon
  exact exists_exchange_of_hasSide hG hc hι hkeep hsingle hb hb' hX hd hcut.hasSide

end HandleCalculus.Calculus

end
