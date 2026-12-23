/-
Moving squares in a thickened surface are kept upward by a motion of the surface.
-/
import Canon.Lemmas.Analysis.CompactFamilyBijective
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Links2.Proofs.SkeinCategory.UprightSquare
import Canon.Lemmas.RibbonGraph.Surface.Generic.TubeMotion

/-!
# Keeping moving squares upward

Finitely many disjoint squares move smoothly in `M × (0, 1)`, for an oriented surface `M`, and are
upward at the first and at the last time. In between they may turn over. A motion of `M × ℝ` with
compact support in `M × (0, 1)`, trivial at both ends, keeps them upward all the time.

## Main results

* `Published2.Links.SkeinCategory.exists_isotopy_of_squares`: moving squares are followed by
  diffeomorphisms.
* `Published2.Links.SkeinCategory.exists_upright_motion`: the motion.
-/

open Set Filter Function RibbonGraphB
open scoped ContDiff Topology Manifold

noncomputable section

namespace Published2.Links.SkeinCategory

/-- **Isotopy extension for squares.** Finitely many disjoint embedded squares which move smoothly
are followed by diffeomorphisms with compact support near their track. -/
theorem exists_isotopy_of_squares {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Type*} [TopologicalSpace N] {charts : ChartedSpace E N}
    {J : ModelWithCorners ℝ E E} (hJ : J = 𝓘(ℝ, E)) {hN : IsManifold J ∞ N} [T2Space N]
    [SigmaCompactSpace N] {ι : Type*} [Finite ι] {κ : ι → ℝ × ℝ × ℝ → N} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hO1 : unitSquare ⊆ O)
    (hκ : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (κ c) (Icc (0 : ℝ) 1 ×ˢ O))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun p => κ c (t, p)) q))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      κ c (t, q) = κ c' (t, q') → c = c' ∧ q = q')
    {W : Set N} (hW : IsOpen W)
    (hκW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, κ c (t, q) ∈ W) :
    ∃ (Φ : ℝ → N ≃ₘ^∞⟮J, J⟯ N) (σ : ℝ → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × N => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × N => (Φ p.1).symm p.2) ∧
      (∀ y, Φ 0 y = y) ∧ (∃ C, IsCompact C ∧ C ⊆ W ∧ ∀ t, ∀ y ∉ C, Φ t y = y) ∧
      ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧ (∀ t, σ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t c, ∀ q ∈ unitSquare, Φ t (κ c (0, q)) = κ c (σ t, q) := by
  subst hJ
  let tι : TopologicalSpace ι := ⊥
  have hι : DiscreteTopology ι := ⟨rfl⟩
  let cι : ChartedSpace PUnit.{1} ι := ChartedSpace.ofDiscreteTopology
  have mι : IsManifold 𝓘(ℝ, PUnit.{1}) ∞ ι := IsManifold.of_discreteTopology ∞
  have hF : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, PUnit.{1}).prod 𝓘(ℝ, ℝ × ℝ))) 𝓘(ℝ, E) ∞
      (fun z : ℝ × ι × ℝ × ℝ => κ z.2.1 (z.1, z.2.2)) (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ O)) := by
    rintro ⟨t, c, q⟩ ⟨ht, -, hq⟩
    have hm : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, PUnit.{1}).prod 𝓘(ℝ, ℝ × ℝ))) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        fun z : ℝ × ι × ℝ × ℝ => (z.1, z.2.2) :=
      contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)
    refine (((hκ c).comp hm.contMDiffOn (s := Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ O))
      fun z hz => ⟨hz.1, hz.2.2⟩) (t, c, q) ⟨ht, trivial, hq⟩).congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds (((isOpen_discrete {c}).preimage
      (continuous_fst.comp continuous_snd)).mem_nhds rfl)] with z hz
    have hz' : z.2.1 = c := hz
    rw [hz']
    rfl
  obtain ⟨Φ, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    HandleCalculus.Isotopy.exists_isotopy_of_family (isOpen_univ.prod hO) hF
      (K := univ ×ˢ unitSquare)
      (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)) (prod_mono Subset.rfl hO1)
      (fun t ht => by
        rintro ⟨c, q⟩ ⟨-, hq⟩ ⟨c', q'⟩ ⟨-, hq'⟩ h
        obtain ⟨rfl, rfl⟩ := hinj t ht c c' q hq q' hq' h
        rfl)
      (fun t ht ⟨c, q⟩ ⟨_, hq⟩ => by
        have he : (fun x : ι × ℝ × ℝ => κ x.1 (t, x.2)) =ᶠ[𝓝 (c, q)]
            (fun p => κ c (t, p)) ∘ Prod.snd := by
          filter_upwards [((isOpen_discrete {c}).preimage continuous_fst).mem_nhds rfl] with z hz
          have hz' : z.1 = c := hz
          simp [hz']
        have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun p => κ c (t, p)) q :=
          ((((hκ c).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
            fun p hp => ⟨ht, hp⟩) q (hO1 hq)).contMDiffAt (hO.mem_nhds (hO1 hq))).mdifferentiableAt
              (by simp)
        rw [he.mfderiv_eq, mfderiv_comp (c, q) hd mdifferentiableAt_snd, mfderiv_snd]
        exact (himm t ht c q hq).comp fun v w h =>
          Prod.ext (Subsingleton.elim (α := PUnit) _ _) h) hW
      (fun t ht ⟨c, q⟩ ⟨_, hq⟩ => hκW t ht c q hq)
  exact ⟨Φ, σ, h1, h2, h3, h4, h5, h6, h7, h8, fun t c q hq => h9 t (c, q) ⟨trivial, hq⟩⟩

/-- Finitely many motions with disjoint supports are made at once. -/
theorem exists_joint_motion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {ι : Type*} [Finite ι] {Φ : ι → ℝ → N → N}
    (hΦ : ∀ c, ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun p : ℝ × N => Φ c p.1 p.2)
    (hinj : ∀ c t, Injective (Φ c t)) (himm : ∀ c t x, Injective (mfderiv J J (Φ c t) x))
    {S : ι → Set N} (hS : Pairwise fun c c' => Disjoint (S c) (S c'))
    (hfix : ∀ c t, ∀ x ∉ S c, Φ c t x = x) :
    ∃ Ψ : ℝ → N → N, ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × N => Ψ p.1 p.2) ∧
      (∀ t, Injective (Ψ t)) ∧ (∀ t x, Injective (mfderiv J J (Ψ t) x)) ∧
      (∀ t x, (∀ c, Φ c t x = x) → Ψ t x = x) ∧ ∀ c t, ∀ x ∈ S c, Ψ t x = Φ c t x := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ Ψ : ℝ → N → N,
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × N => Ψ p.1 p.2) ∧
      (∀ t, Injective (Ψ t)) ∧ (∀ t x, Injective (mfderiv J J (Ψ t) x)) ∧
      (∀ t x, (∀ c ∈ s, Φ c t x = x) → Ψ t x = x) ∧ ∀ c ∈ s, ∀ t, ∀ x ∈ S c, Ψ t x = Φ c t x by
    obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := h Finset.univ
    exact ⟨Ψ, h1, h2, h3, fun t x h => h4 t x fun c _ => h c, fun c => h5 c (Finset.mem_univ c)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ x => x, contMDiff_snd, fun t => injective_id, fun t x => ?_, fun _ _ _ => rfl,
      fun c hc => absurd hc (Finset.notMem_empty c)⟩
    rw [show (fun x : N => x) = id from rfl, mfderiv_id]
    exact injective_id
  | insert a s ha ih =>
    obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := ih
    have hsl : ∀ {F : ℝ → N → N}, ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × N => F p.1 p.2) →
        ∀ t x, MDifferentiableAt J J (F t) x := fun hF t x =>
      (hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    refine ⟨fun t x => Φ a t (Ψ t x), (hΦ a).comp (contMDiff_fst.prodMk h1),
      fun t => (hinj a t).comp (h2 t), fun t x => ?_, fun t x h => ?_, fun c hc t x hx => ?_⟩
    · show Injective (mfderiv J J (Φ a t ∘ Ψ t) x)
      rw [mfderiv_comp x (hsl (hΦ a) t _) (hsl h1 t x)]
      exact (himm a t _).comp (h3 t x)
    · show Φ a t (Ψ t x) = x
      rw [h4 t x fun c hc => h c (Finset.mem_insert_of_mem hc)]
      exact h a (Finset.mem_insert_self a s)
    · show Φ a t (Ψ t x) = Φ c t x
      rcases Finset.mem_insert.1 hc with rfl | hc
      · rw [h4 t x fun c' hc' => hfix c' t x fun hx' =>
          (hS fun e : c = c' => ha (e ▸ hc')).le_bot ⟨hx, hx'⟩]
      · have hca : c ≠ a := fun e => ha (e ▸ hc)
        have hcS : Φ c t x ∈ S c := by
          by_contra hn
          exact hn ((hinj c t (hfix c t _ hn)).symm ▸ hx)
        rw [h5 c hc t x hx]
        exact hfix a t _ fun h => (hS hca).le_bot ⟨hcS, h⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [T2Space M]

/-- Isotopy extension for squares in `M × ℝ`. -/
theorem exists_isotopy_of_squares_surface [SigmaCompactSpace M] {ι : Type*} [Finite ι]
    {κ : ι → ℝ × ℝ × ℝ → M × ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hO1 : unitSquare ⊆ O)
    (hκ : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (κ c)
      (Icc (0 : ℝ) 1 ×ˢ O))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (fun p => κ c (t, p)) q))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      κ c (t, q) = κ c' (t, q') → c = c' ∧ q = q')
    {W : Set (M × ℝ)} (hW : IsOpen W)
    (hκW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, κ c (t, q) ∈ W) :
    ∃ (Φ : ℝ → (M × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)⟯ (M × ℝ))
      (σ : ℝ → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × M × ℝ => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × M × ℝ => (Φ p.1).symm p.2) ∧
      (∀ y, Φ 0 y = y) ∧ (∃ C, IsCompact C ∧ C ⊆ W ∧ ∀ t, ∀ y ∉ C, Φ t y = y) ∧
      ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧ (∀ t, σ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t c, ∀ q ∈ unitSquare, Φ t (κ c (0, q)) = κ c (σ t, q) :=
  exists_isotopy_of_squares (N := M × ℝ) (J := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
    (charts := (inferInstance : ChartedSpace (ModelProd (ℝ × ℝ) ℝ) (M × ℝ)))
    (hN := (inferInstance : IsManifold (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (M × ℝ)))
    modelWithCornersSelf_prod.symm hO hO1 hκ himm hinj hW hκW

/-- A motion of space supported near one square is made in `M × ℝ`. -/
theorem exists_motion_in_tube {T : ℝ × ℝ × ℝ → M × ℝ} {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    (hT : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ T W)
    (hdet : ∀ v ∈ W, 0 < det3 (spaceDeriv T v (1, 0, 0)) (spaceDeriv T v (0, 1, 0))
      (spaceDeriv T v (0, 0, 1))) (hinj : InjOn T W) {k : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hk : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => k z.1 z.2) {Z : Set (ℝ × ℝ × ℝ)}
    (hZ : IsCompact Z) (hZW : Z ⊆ W) (hfix : ∀ t, ∀ v ∉ Z, k t v = v)
    (hmaps : ∀ t, ∀ v ∈ Z, k t v ∈ Z) (hend : ∀ t, t ≤ 0 ∨ 1 ≤ t → ∀ v, k t v = v)
    (hkinj : ∀ t, Injective (k t))
    (hkdet : ∀ t v, 0 < det3 (fderiv ℝ (k t) v (1, 0, 0)) (fderiv ℝ (k t) v (0, 1, 0))
      (fderiv ℝ (k t) v (0, 0, 1))) :
    ∃ Φ : ℝ → M × ℝ → M × ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × M × ℝ => Φ p.1 p.2) ∧
      (∀ t, Injective (Φ t)) ∧
      (∀ t x, Injective (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (Φ t) x)) ∧
      (∀ t, ∀ x ∉ T '' Z, Φ t x = x) ∧ (∀ t, t ≤ 0 ∨ 1 ≤ t → ∀ x, Φ t x = x) ∧
      ∀ t, ∀ v ∈ W, Φ t (T v) = T (k t v) := by
  have hTs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun w : ℝ × ℝ × ℝ × ℝ => T w.2) (univ ×ˢ W) :=
    hT.comp contDiff_snd.contMDiff.contMDiffOn fun w hw => hw.2
  have hWo : IsOpen (univ ×ˢ W : Set (ℝ × ℝ × ℝ × ℝ)) := isOpen_univ.prod hW
  obtain ⟨Φ, h1, h2, h3, h4⟩ := exists_tube_motion (ι := Unit) (T := fun _ w => T w.2) hWo
    (fun _ => hTs) (fun _ w hw => hdet w.2 hw.2)
    (fun _ w hw => isLocalDiffeomorphAt_timeTube hWo hTs hw (hdet w.2 hw.2))
    (fun _ _ w hw w' hw' he h => ⟨rfl, Prod.ext he (hinj hw.2 hw'.2 h)⟩)
    (P := ℝ) (fun _ => k) (hk.comp contDiff_snd) (Z := Icc 0 1 ×ˢ Z) (isCompact_Icc.prod hZ)
    (prod_mono (subset_univ _) hZW)
    (fun _ t v h => by
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · exact hfix t v fun hv => h ⟨ht, hv⟩
      · exact hend t (by
          by_contra! h'
          exact ht ⟨h'.1.le, h'.2.le⟩) v)
    (fun _ t v h => ⟨h.1, hmaps t v h.2⟩)
  have hbij : ∀ t, Bijective (k t) := fun t => ⟨hkinj t, CompactFamily.surjective_of_eq_self
    (hk.comp (contDiff_const.prodMk contDiff_id)) (fun v => by
      have hi : Injective (fderiv ℝ (k t) v) := injective_of_det3_pos _ (hkdet t v)
      exact ((LinearMap.isUnit_iff_isUnit_det _).1
        ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 hi))).ne_zero) hZ (hfix t)⟩
  have h5 := fun t => h4 0 t (hbij t) (hkdet t)
  have hfixT : ∀ t, ∀ x ∉ T '' Z, Φ 0 t x = x := fun t x hx =>
    h3 0 t x fun _ w hw he => hx ⟨w.2, hw.2, congrArg Prod.snd he⟩
  have happ : ∀ t, ∀ v ∈ W, Φ 0 t (T v) = T (k t v) := fun t v hv => h2 0 () (t, v) ⟨trivial, hv⟩
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × M × ℝ => Φ 0 p.1 p.2 :=
    h1.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨Φ 0, hs, fun t => (h5 t).1.1, fun t x => ?_, hfixT, fun t ht x => ?_, happ⟩
  · have hi := injective_of_det3_pos (spaceMapCLM (Φ 0 t) x) ((h5 t).2 x)
    have hd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (Φ 0 t) x :=
      (hs.comp (contMDiff_const (c := t).prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have he := fun v : (ℝ × ℝ) × ℝ =>
      spaceMapCLM_eq_mfderiv hd (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ v)
    exact fun v w h => (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).injective
      (hi ((he v).trans ((congrArg (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ) h).trans
        (he w).symm)))
  · by_cases hx : x ∈ T '' Z
    · obtain ⟨v, hv, rfl⟩ := hx
      rw [happ t v (hZW hv), hend t ht]
    · exact hfixT t x hx

omit [T2Space M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- The differential of a function of a parametrised piece of `M × ℝ` has no zero. -/
theorem fderiv_height_ne_zero {T : ℝ × ℝ × ℝ → M × ℝ} {v : ℝ × ℝ × ℝ}
    (hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) T v)
    (hdet : 0 < det3 (spaceDeriv T v (1, 0, 0)) (spaceDeriv T v (0, 1, 0))
      (spaceDeriv T v (0, 0, 1)))
    (Φ : (M × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)⟯ (M × ℝ)) :
    fderiv ℝ (fun u => (Φ (T u)).2) v ≠ 0 := by
  have hΦ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Φ (T v) :=
    Φ.contMDiff.mdifferentiableAt (by simp)
  obtain ⟨L, hL⟩ := exists_spaceDerivCLM T v
  have hLi : Injective L := injective_of_det3_pos L (by simpa only [hL] using hdet)
  set A := Φ.mfderivToContinuousLinearEquiv (by simp) (T v)
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hLi
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ (A.symm ((0, 1) : (ℝ × ℝ) × ℝ)))
  intro h0
  have h1 := spaceDeriv_comp_space hΦ hT u
  rw [← hL, show L u = _ from hu, spaceMapCLM_eq_mfderiv hΦ] at h1
  refine zero_ne_one (α := ℝ) ?_
  calc (0 : ℝ) = (spaceDeriv (fun y => Φ (T y)) v u).2.2 :=
        (congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ => L u) h0).symm
    _ = 1 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) (h1.trans
        (congrArg (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)
          (A.apply_symm_apply ((0, 1) : (ℝ × ℝ) × ℝ))))

omit [T2Space M] [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- Functions of the plane that agree on the unit square have the same differential at its points
where they are differentiable. -/
theorem fderiv_eq_of_eqOn_square {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (h : EqOn f g unitSquare) (hq : q ∈ unitSquare) :
    fderiv ℝ f q = fderiv ℝ g q := by
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  rw [← hf.fderivWithin hu, ← hg.fderivWithin hu]
  exact fderivWithin_congr h (h hq)

variable [IsOrientedAtlas M] [SigmaCompactSpace M]

/-- **Moving squares are kept upward.** Disjoint embedded squares which move smoothly in
`M × (0, 1)` and are upward at the times `0` and `1` are, on a slower schedule `θ`, kept upward by a
motion of `M × ℝ` with support away from the faces, which is trivial up to the time `0` and from
the time `1` on. -/
theorem exists_upright_motion {ι : Type*} [Finite ι] {κ : ι → ℝ × ℝ × ℝ → M × ℝ}
    (hκ : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (κ c))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (fun p => κ c (t, p)) q))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      κ c (t, q) = κ c' (t, q') → c = c' ∧ q = q')
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, (κ c (t, q)).2 ∈ Ioo (0 : ℝ) 1)
    (h0 : ∀ c, ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => (κ c (0, p)).2) q (0, 1))
    (h1 : ∀ c, ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => (κ c (1, p)).2) q (0, 1)) :
    ∃ (θ : ℝ → ℝ) (G : ℝ → M × ℝ → M × ℝ) (η : ℝ), ContDiff ℝ ∞ θ ∧ (∀ t ≤ 0, θ t = 0) ∧
      (∀ t, 1 ≤ t → θ t = 1) ∧ 0 < η ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × M × ℝ => G p.1 p.2) ∧
      (∀ t, Injective (G t)) ∧
      (∀ t x, Injective (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (G t) x)) ∧
      (∀ t x, x.2 ∉ Icc η (1 - η) → G t x = x) ∧ (∀ t, t ≤ 0 ∨ 1 ≤ t → ∀ x, G t x = x) ∧
      ∀ t c, ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => (G t (κ c (θ t, p))).2) q (0, 1) := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the squares are followed by diffeomorphisms
  obtain ⟨Φ, σ, hΦ, hΦ', hΦ0, ⟨C, hC, hCW, hCfix⟩, hσ, hσ0, hσ1, hσI, hfol⟩ :=
    exists_isotopy_of_squares_surface isOpen_univ (subset_univ _) (fun c => (hκ c).contMDiffOn)
      himm hinj (W := {x | x.2 ∈ Ioo (0 : ℝ) 1}) (isOpen_Ioo.preimage continuous_snd) hin
  -- tubes about the first squares
  have hd : ∀ t c q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun p => κ c (t, p)) q := fun t c q =>
    ((hκ c).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)
  obtain ⟨T, W, hW, hW0, hT, hT0, hTh, hTdet, -, hTinj, hTN⟩ := exists_tubes
    (κ := fun _ c q => κ c (0, q))
    (fun c => (hκ c).comp (contDiff_const.prodMk contDiff_snd).contMDiff)
    (fun _ _ c q hq v w h => himm 0 hz c q hq ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).injective
      ((spaceDeriv_eq_mfderiv (hd 0 c q) v).symm.trans
        (h.trans (spaceDeriv_eq_mfderiv (hd 0 c q) w)))))
    (fun _ _ => h0) (fun _ _ => hinj 0 hz) (N := {z : ℝ × M × ℝ | z.2.2 ∈ Ioo (0 : ℝ) 1})
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)) (fun _ _ => hin 0 hz)
  set W₀ : Set (ℝ × ℝ × ℝ) := {v | ((0 : ℝ), v) ∈ W} with hW₀
  have hW₀o : IsOpen W₀ := hW.preimage (Continuous.prodMk_right 0)
  have hsq : ∀ q ∈ unitSquare, ((q.1, q.2, 0) : ℝ × ℝ × ℝ) ∈ W₀ := fun q hq => hW0 0 hz q hq
  have hTs : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun v => T c (0, v)) W₀ := fun c =>
    (hT c).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun v hv => hv
  set h : ι → ℝ → ℝ × ℝ × ℝ → ℝ := fun c s v => (Φ s (T c (0, v))).2 with hh
  have hhs : ∀ c, ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => h c z.1 z.2) (univ ×ˢ W₀) := fun c => by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞
        (fun z : ℝ × ℝ × ℝ × ℝ => (z.1, T c (0, z.2))) (univ ×ˢ W₀) :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((hTs c).comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2)
    exact contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn (hΦ.comp_contMDiffOn h1))
  have hTd : ∀ c, ∀ v ∈ W₀, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun v => T c (0, v)) v := fun c v hv =>
    ((hTs c).contMDiffAt (hW₀o.mem_nhds hv)).mdifferentiableAt (by simp)
  have hhd : ∀ c s, ∀ v ∈ W₀, DifferentiableAt ℝ (h c s) v := fun c s v hv =>
    (((hhs c).contDiffAt ((isOpen_univ.prod hW₀o).mem_nhds (⟨trivial, hv⟩ :
      (s, v) ∈ univ ×ˢ W₀))).comp v (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt
        (by simp)
  have hι : ∀ q : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) q := fun q =>
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
  have hslice : ∀ c s, ∀ q ∈ unitSquare, fderiv ℝ (h c s) (q.1, q.2, 0) (0, 1, 0) =
      fderiv ℝ (fun p : ℝ × ℝ => h c s (p.1, p.2, 0)) q (0, 1) := fun c s q hq => by
    have he := (HasFDerivAt.comp (f := fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ))) q
      (hhd c s _ (hsq q hq)).hasFDerivAt (hι q)).fderiv
    show _ = fderiv ℝ (h c s ∘ fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ))) q (0, 1)
    rw [he]
    simp
  have hfirst : ∀ c s, ∀ q ∈ unitSquare, h c s (q.1, q.2, 0) = (κ c (σ s, q)).2 :=
    fun c s q hq => by
      show (Φ s (T c (0, q.1, q.2, 0))).2 = _
      rw [hT0, hfol s c q hq]
  have hend : ∀ c s, ∀ q ∈ unitSquare, fderiv ℝ (h c s) (q.1, q.2, 0) (0, 1, 0) =
      fderiv ℝ (fun p => (κ c (σ s, p)).2) q (0, 1) := fun c s q hq => by
    have hc := DifferentiableAt.comp (f := fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ))) q
      (hhd c s _ (hsq q hq)) (hι q).differentiableAt
    rw [hslice c s q hq, fderiv_eq_of_eqOn_square (f := fun p : ℝ × ℝ => h c s (p.1, p.2, 0)) hc
      (hd (σ s) c q).snd.differentiableAt (hfirst c s) hq]
  have hmid : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ W₀ := hsq (1 / 2, 1 / 2) (by norm_num [unitSquare])
  have key := fun c => exists_upright_coordinates hW₀o hsq (hhs c)
    (fun s _ => fderiv_height_ne_zero (hTd c _ hmid) (hTdet c (0, _) hmid) (Φ s))
    (fun q hq => by rw [hend c 0 q hq, hσ0]; exact h0 c q hq)
    (fun q hq => by rw [hend c 1 q hq, hσ1]; exact h1 c q hq)
  choose k Z hk hZ hZW hkfix hkmaps hkend hkinj hkdet hkup using key
  -- the motions near the first squares
  choose Ψ hΨ hΨinj hΨimm hΨfix hΨend hΨT using fun c => exists_motion_in_tube hW₀o (hTs c)
    (fun v hv => hTdet c (0, v) hv)
    (fun v hv w hw he => congrArg Prod.snd (hTinj c c (0, v) hv (0, w) hw rfl he).2) (hk c) (hZ c)
    (hZW c) (hkfix c) (hkmaps c) (hkend c) (hkinj c) (hkdet c)
  obtain ⟨X, hX, hXinj, hXimm, hXfix, hXS⟩ := exists_joint_motion hΨ hΨinj hΨimm
    (S := fun c => (fun v => T c (0, v)) '' Z c) (fun c c' hcc => disjoint_left.2 (by
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, he⟩
      exact hcc (hTinj c' c (0, w) (hZW c' hw) (0, v) (hZW c hv) rfl he).1.symm)) hΨfix
  have hXT : ∀ c t, ∀ v ∈ W₀, X t (T c (0, v)) = T c (0, k c t v) := fun c t v hv => by
    by_cases hvZ : v ∈ Z c
    · rw [hXS c t _ ⟨v, hvZ, rfl⟩, hΨT c t v hv]
    · rw [hkfix c t v hvZ]
      refine hXfix t _ fun c' => hΨfix c' t _ ?_
      rintro ⟨w, hw, he⟩
      obtain ⟨rfl, h2⟩ := hTinj c' c (0, w) (hZW c' hw) (0, v) hv rfl he
      obtain rfl : w = v := congrArg Prod.snd h2
      exact hvZ hw
  set τ : ℝ → ℝ := fun t => turnTime (moveTime t) with hτ
  have hτs : ContDiff ℝ ∞ τ := contDiff_turnTime.comp contDiff_moveTime
  have hτI : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- the track of the moved pieces keeps away from the faces
  set S : Set (M × ℝ) := ⋃ c, (fun v => T c (0, v)) '' Z c with hS
  have hSc : IsCompact S := isCompact_iUnion fun c =>
    (hZ c).image_of_continuousOn ((hTs c).continuousOn.mono (hZW c))
  have hSfix : ∀ t, ∀ x ∉ S, X t x = x := fun t x hx =>
    hXfix t x fun c => hΨfix c t x fun h => hx (mem_iUnion.2 ⟨c, h⟩)
  have hKc : IsCompact ((fun p : ℝ × M × ℝ => Φ p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ S)) :=
    (isCompact_Icc.prod hSc).image hΦ.continuous
  obtain ⟨η, hη, hηK⟩ := hKc.exists_forall_le' (f := fun x : M × ℝ => min x.2 (1 - x.2))
    (continuous_snd.min (continuous_const.sub continuous_snd)).continuousOn (a := 0) (by
      rintro _ ⟨⟨s, x⟩, ⟨-, hx⟩, rfl⟩
      obtain ⟨c, v, hv, rfl⟩ := mem_iUnion.1 hx
      have h1 : (Φ s (T c (0, v))).2 ∈ Ioo (0 : ℝ) 1 := by
        by_contra hn
        have h2 := hCfix s _ fun h => hn (hCW h)
        rw [(Φ s).injective h2] at hn
        exact hn (hTN c (0, v) (hZW c hv))
      exact lt_min h1.1 (sub_pos.2 h1.2))
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × M × ℝ => Φ (τ p.1) (X p.1 ((Φ (τ p.1)).symm p.2)) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞ fun p : ℝ × M × ℝ => (τ p.1, p.2) :=
      (hτs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact hΦ.comp ((hτs.contMDiff.comp contMDiff_fst).prodMk
      (hX.comp (contMDiff_fst.prodMk (hΦ'.comp h1))))
  refine ⟨fun t => σ (τ t), fun t x => Φ (τ t) (X t ((Φ (τ t)).symm x)), η, hσ.comp hτs,
    fun t ht => ?_, fun t ht => ?_, hη, hG, fun t => (Φ _).injective.comp ((hXinj t).comp
      (Φ _).symm.injective), fun t x => ?_, fun t x hx => ?_, fun t ht x => ?_, fun t c q hq => ?_⟩
  · show σ (turnTime (moveTime t)) = 0
    rw [show moveTime t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), turnTime_zero,
      hσ0]
  · show σ (turnTime (moveTime t)) = 1
    rw [show moveTime t = 1 from Real.smoothTransition.one_of_one_le (by linarith), turnTime_one,
      hσ1]
  · have e1 : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (Φ (τ t)).symm x := (Φ (τ t)).symm.contMDiff.mdifferentiableAt (by simp)
    have e2 : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (X t) ((Φ (τ t)).symm x) :=
      (hX.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have e3 : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (Φ (τ t)) (X t ((Φ (τ t)).symm x)) := (Φ (τ t)).contMDiff.mdifferentiableAt (by simp)
    show Injective (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (Φ (τ t) ∘ X t ∘ (Φ (τ t)).symm) x)
    rw [mfderiv_comp x e3 (e2.comp x e1), mfderiv_comp x e2 e1]
    exact (((Φ (τ t)).mfderivToContinuousLinearEquiv (by simp) _).injective).comp
      ((hXimm t _).comp ((Φ (τ t)).symm.mfderivToContinuousLinearEquiv (by simp) x).injective)
  · show Φ (τ t) (X t ((Φ (τ t)).symm x)) = x
    rw [hSfix t _ fun h => hx ?_, (Φ (τ t)).apply_symm_apply]
    have h1 := hηK x ⟨(τ t, (Φ (τ t)).symm x), ⟨hτI t, h⟩, (Φ (τ t)).apply_symm_apply x⟩
    exact ⟨h1.trans (min_le_left _ _), by linarith [h1.trans (min_le_right _ _)]⟩
  · show Φ (τ t) (X t ((Φ (τ t)).symm x)) = x
    rw [hXfix t _ fun c => hΨend c t ht _, (Φ (τ t)).apply_symm_apply]
  · have hkW : (k c t (q.1, q.2, 0)) ∈ W₀ := by
      by_cases hv : ((q.1, q.2, 0) : ℝ × ℝ × ℝ) ∈ Z c
      · exact hZW c (hkmaps c t _ hv)
      · rw [hkfix c t _ hv]
        exact hsq q hq
    have hkd : DifferentiableAt ℝ (k c t) (q.1, q.2, 0) :=
      ((hk c).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    have hc := DifferentiableAt.comp (g := h c (τ t)) (f := fun p : ℝ × ℝ => k c t (p.1, p.2, 0)) q
      (hhd c (τ t) _ hkW) (DifferentiableAt.comp (f := fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ))) q hkd
        (hι q).differentiableAt)
    have hl : DifferentiableAt ℝ
        (fun p => (Φ (τ t) (X t ((Φ (τ t)).symm (κ c (σ (τ t), p))))).2) q :=
      (((hG.comp (contMDiff_const.prodMk contMDiff_id)).comp ((hκ c).comp
        (contDiff_const.prodMk contDiff_id).contMDiff)).mdifferentiableAt
          (by simp)).snd.differentiableAt
    show 0 < fderiv ℝ (fun p => (Φ (τ t) (X t ((Φ (τ t)).symm (κ c (σ (τ t), p))))).2) q (0, 1)
    rw [fderiv_eq_of_eqOn_square hl hc (fun p hp => ?_) hq]
    · exact hkup c t q hq
    · show (Φ (τ t) (X t ((Φ (τ t)).symm (κ c (σ (τ t), p))))).2 = (Φ (τ t) (T c (0, _))).2
      rw [← hfol (τ t) c p hp, (Φ (τ t)).symm_apply_apply, ← hXT c t _ (hsq p hp), hT0]

end Published2.Links.SkeinCategory
