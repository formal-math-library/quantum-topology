/-
Diagonal systems of null curves and standard Heegaard splittings.
-/
import Canon.Bridge.Proofs.Waldhausen.BandCircle
import Canon.Bridge.Proofs.Waldhausen.CrossingPairs
import Canon.Lemmas.Links2.Proofs.Heegaard.DisjointDiscs
import Canon.Lemmas.Links2.Proofs.Heegaard.LayeredSetting
import Canon.Lemmas.Links2.Proofs.Heegaard.LevelBicollar
import Canon.Lemmas.Surface.DiscType
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Systems

/-!
# Diagonal systems and standard Heegaard splittings

The proof of Waldhausen's theorem on the three-sphere gives a surface of genus `g` as the zero set
of a function `h` on a three-manifold.  A diagonal system consists of `g` curves of the surface that
are null in the side `0 ≤ h`, and `g` curves that are null in the side `h ≤ 0`, such that the curves
with the same number cross once and all others are disjoint.  For functions on space these are the
dual systems of meridians of the official standard Heegaard splittings, for every function and every
system.  In every other three-manifold they are the systems with the same properties: the curves are
officially geometrically dual and bound disjoint discs on the two sides.

## Main results

* `Published2.Links.Heegaard.exists_diagonalSystem_iff`: diagonal systems in a three-manifold.
* `Published2.Links.Heegaard.exists_diagonalSystem_iff_isStandardSplitting`: in space, for a given
  bicollar of the surface.
* `Published2.Links.Heegaard.exists_diagonalSystem_iff_exists_splitting`: in space, for every
  function.
-/

open Function Metric Set Topology WaldhausenSphere
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.Links.Heegaard

open Links.Surface (onCircle onCircle_exp range_onCircle)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}
  {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {C : F × ℝ → N}
  {V : Set N}

/-- The derivative of the collar along its surface. -/
private theorem hasMFDerivAt_level (hC : Canon.IsSideCollar C V) (q : F) :
    HasMFDerivAt (𝓡 2) (𝓡 3) (fun p => C (p, 0)) q
      ((mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (q, 0)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0)) :=
  ((hC.isLocalDiffeomorph.mdifferentiable (by simp) _).hasMFDerivAt).comp q
    ((hasMFDerivAt_id q).prodMk (hasMFDerivAt_const (0 : ℝ) q))

/-- The collar carries a curve to the core that it parametrises. -/
private theorem image_range {a : Band h}
    {x : Canon.SimpleClosedCurve (𝓡 2) F} (hx : ∀ t, C (x t, 0) = a.circleCurve t) :
    (fun p => C (p, 0)) '' x.range = a.core := by
  rw [← a.range_circleCurve, Canon.SimpleClosedCurve.range, Canon.SimpleClosedCurve.range,
    ← range_comp]
  exact congrArg range (funext hx)

/-- Two curves on the surface of a collar cross once exactly when the bands with these cores do. -/
theorem meetsOnce_iff_crossesOnce [IsManifold (𝓡 2) ∞ F] (hC : Canon.IsSideCollar C V)
    {a b : Band h} {x y : Canon.SimpleClosedCurve (𝓡 2) F}
    (hx : ∀ t, C (x t, 0) = a.circleCurve t) (hy : ∀ t, C (y t, 0) = b.circleCurve t) :
    x.MeetsOnce y ↔ a.CrossesOnce b := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hinj : Injective fun p : F => C (p, 0) := fun p q e => congrArg Prod.fst (hC.injective e)
  constructor
  · intro hxy
    obtain ⟨p, hp⟩ := ncard_eq_one.1 hxy.2
    obtain ⟨⟨s, hs⟩, t, ht⟩ := hp.superset (mem_singleton p)
    have hst : x s = y t := hs.trans ht.symm
    have hn (u : ℝ) : ‖Complex.exp (2 * π * Complex.I * u)‖ = 1 := by simp [Complex.norm_exp]
    refine ⟨_, _, hn s, hn t, ?_, ?_, ?_⟩
    · exact ((hx s).symm.trans (congrArg (fun p => C (p, 0)) hst)).trans (hy t)
    · rw [← image_range hx, ← image_range hy, ← image_inter hinj, hp, image_singleton, ← hs]
      exact congrArg singleton (hx s)
    -- the velocities on the surface are carried to those in the manifold
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 2) (𝓡 3) (fun p => C (p, 0)) (x s) with hL
    have hLi : Injective L := by
      rw [hL, (hasMFDerivAt_level hC (x s)).mfderiv]
      exact (hC.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp)
        (x s, (0 : ℝ))).injective.comp fun u v huv => congrArg Prod.fst huv
    have hvel : ∀ {c : Band h} {z : Canon.SimpleClosedCurve (𝓡 2) F},
        (∀ t, C (z t, 0) = c.circleCurve t) → ∀ u, mfderiv (𝓡 2) (𝓡 3) (fun p => C (p, 0)) (z u)
          (z.velocity u) = (2 * π) • c.velocity (Complex.exp (2 * π * Complex.I * u)) :=
      fun {c z} hz u => by
        rw [← c.velocity_circleCurve]
        unfold Canon.SimpleClosedCurve.velocity
        rw [show c.circleCurve.toFun = (fun p => C (p, 0)) ∘ z.toFun from
          funext fun w => (hz w).symm, mfderiv_comp u
            (hasMFDerivAt_level hC (z u)).mdifferentiableAt
            (z.contMDiff_toFun.mdifferentiableAt (by simp))]
        rfl
    have hli : LinearIndependent ℝ ![x.velocity s, y.velocity t] := by
      refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
      rw [Matrix.range_cons_cons_empty]
      exact (hxy.1 s t hst).ge
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro c d hcd
    refine hli c d (hLi ?_)
    have h1 : L (x.velocity s) = (2 * π) • a.velocity (Complex.exp (2 * π * Complex.I * s)) :=
      hvel hx s
    have h2 : L (y.velocity t) = (2 * π) • b.velocity (Complex.exp (2 * π * Complex.I * t)) := by
      rw [hL, hst]
      exact hvel hy t
    rw [map_add, map_smul, map_smul, h1, h2, smul_comm c, smul_comm d, ← smul_add, hcd, smul_zero,
      map_zero]
  · rintro ⟨z, w, hz, hw, hzw, hint, hli⟩
    obtain ⟨s, rfl⟩ := Band.exists_turn_eq hz
    obtain ⟨t, rfl⟩ := Band.exists_turn_eq hw
    refine hC.meetsOnce hx hy (s := s) (t := t) hzw ?_ ?_
    · rw [Band.range_circleCurve, Band.range_circleCurve, hint]
      rfl
    · rw [Band.velocity_circleCurve, Band.velocity_circleCurve]
      convert hli.units_smul fun _ => Units.mk0 (2 * π : ℝ) h2π using 1
      funext k
      fin_cases k <;> simp [Units.smul_def]

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- The boundary circle of a smooth disc that lies in a regular zero set is the core of a band. -/
theorem exists_band_of_isSmoothDisc (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {D A : Set N}
    (hD : Manifold3.IsSmoothDisc D A) (hA : A ⊆ {x | h x = 0}) : ∃ a : Band h, a.core = A := by
  obtain ⟨f, ⟨U, hUo, hU, hf⟩, hi, hd, -, rfl⟩ := hD
  obtain ⟨a, ha⟩ := Manifold3.exists_band_of_disc hh hreg hUo hU hf hi hd
    fun z hz => hA (mem_image_of_mem f hz)
  exact ⟨a, ha.image_eq⟩

variable [IsManifold (𝓡 2) ∞ F] {g : ℕ}

/-- **Diagonal systems.**  In every three-manifold, two families of curves of a surface of genus `g`
given by a function are the cores of a diagonal system exactly when they are officially
geometrically dual and officially bound disjoint discs on the two sides. -/
theorem exists_diagonalSystem_iff (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hg : HasGenus h g)
    (hC : Manifold.IsBicollarBounding (𝓡 2) (𝓡 3) C {x | 0 < h x}) (A B : Fin g → Set N) :
    (∃ D : DiagonalSystem h g, (∀ i, (D.a i).core = A i) ∧ ∀ i, (D.b i).core = B i) ↔
      (∃ α β : Fin g → Circle → F, Heegaard.IsGeometricallyDual (𝓡 2) α β ∧
        (∀ i, (range fun z => C (α i z, 0)) = A i) ∧ ∀ i, (range fun z => C (β i z, 0)) = B i) ∧
      BoundingDiscs.BoundDisjointDiscsIn {x | 0 < h x} A ∧
        BoundingDiscs.BoundDisjointDiscsIn {x | h x < 0} B := by
  have hS : IsCompact {x | h x = 0} := isCompact_iff_compactSpace.2 hg.compactSpace
  have hC' := Manifold.isSideCollar_iff.2 hC
  have hinj : Injective fun p : F => C (p, 0) := fun p q e => congrArg Prod.fst (hC'.injective e)
  have : T2Space F := .of_injective_continuous hinj
    (hC'.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
  have hfr := frontier_pos hh hreg
  have : Nonempty {x | h x = 0} := hg.connectedSpace.toNonempty
  have : Nonempty F := by
    obtain ⟨x, hx⟩ := this
    obtain ⟨q, -, -⟩ := hC'.frontier_eq.subset (hfr.superset hx)
    exact ⟨q.1⟩
  have hcurve (c : Band h) : ∃ x : Canon.SimpleClosedCurve (𝓡 2) F,
      ∀ t, C (x t, 0) = c.circleCurve t := hC'.exists_curve _ <| by
    rw [c.range_circleCurve, hfr]
    exact c.core_subset
  have himg (x : Canon.SimpleClosedCurve (𝓡 2) F) :
      (range fun z => C (onCircle x z, 0)) = (fun p => C (p, 0)) '' x.range := by
    rw [← range_onCircle, ← range_comp]
    rfl
  have hdisj {x y : Canon.SimpleClosedCurve (𝓡 2) F} {a b : Band h}
      (hx : ∀ t, C (x t, 0) = a.circleCurve t) (hy : ∀ t, C (y t, 0) = b.circleCurve t) :
      Disjoint x.range y.range ↔ Disjoint a.core b.core := by
    rw [← image_range hx, ← image_range hy, disjoint_image_iff hinj]
  constructor
  · rintro ⟨D, hA, hB⟩
    choose x hx using fun i => hcurve (D.a i)
    choose y hy using fun i => hcurve (D.b i)
    refine ⟨⟨fun i => onCircle (x i), fun i => onCircle (y i),
      (LayeredSetting.isGeometricallyDual_iff x y).2
        ⟨fun i => (meetsOnce_iff_crossesOnce hC' (hx i) (hy i)).2 (D.crossesOnce i),
          fun i j hij => (hdisj (hx i) (hy j)).2 (D.disjoint_ab i j hij)⟩,
      fun i => (himg _).trans ((image_range (hx i)).trans (hA i)),
      fun i => (himg _).trans ((image_range (hy i)).trans (hB i))⟩, ?_, ?_⟩
    · rw [← (funext hA : (fun i => (D.a i).core) = A)]
      exact (boundDisjointDiscsIn_iff_isNullIn hh hreg hS D.a).2 ⟨D.disjoint_a, D.isNullIn_a⟩
    · rw [← (funext hB : (fun i => (D.b i).core) = B)]
      exact (boundDisjointDiscsIn_neg_iff_isNullIn hh hreg hS D.b).2 ⟨D.disjoint_b, D.isNullIn_b⟩
  · rintro ⟨⟨α, β, hαβ, hα, hβ⟩, hA, hB⟩
    have hsub (γ : Circle → F) : (range fun z => C (γ z, 0)) ⊆ {x | h x = 0} := by
      rw [← hfr, hC'.frontier_eq]
      rintro _ ⟨z, rfl⟩
      exact ⟨(γ z, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    choose a ha using fun i => exists_band_of_isSmoothDisc hh hreg (hA.choose_spec.1 i).1
      (hα i ▸ hsub (α i))
    choose b hb using fun i => exists_band_of_isSmoothDisc hh hreg (hB.choose_spec.1 i).1
      (hβ i ▸ hsub (β i))
    rw [← (funext ha : (fun i => (a i).core) = A)] at hA
    rw [← (funext hb : (fun i => (b i).core) = B)] at hB
    obtain ⟨hda, hna⟩ := (boundDisjointDiscsIn_iff_isNullIn hh hreg hS a).1 hA
    obtain ⟨hdb, hnb⟩ := (boundDisjointDiscsIn_neg_iff_isNullIn hh hreg hS b).1 hB
    choose x hx using fun i => hcurve (a i)
    choose y hy using fun i => hcurve (b i)
    let u (i) := Canon.SimpleClosedCurve.ofCircle _ (hαβ.isSmoothEmbedding_left i)
    let v (i) := Canon.SimpleClosedCurve.ofCircle _ (hαβ.isSmoothEmbedding_right i)
    have hu (i) : onCircle (u i) = α i := LayeredSetting.onCircle_ofCircle _
    have hv (i) : onCircle (v i) = β i := LayeredSetting.onCircle_ofCircle _
    have hux (i) : (u i).range = (x i).range := hinj.image_injective <| by
      rw [image_range (hx i), ha, ← hα, ← himg, hu]
    have hvy (i) : (v i).range = (y i).range := hinj.image_injective <| by
      rw [image_range (hy i), hb, ← hβ, ← himg, hv]
    obtain ⟨hm, hd⟩ := (LayeredSetting.isGeometricallyDual_iff u v).1 (by simpa only [hu, hv])
    exact ⟨diagonalSystemOfPairs hh hreg hS hg a b hna hnb hda hdb
      (fun i j hij => (hdisj (hx i) (hy j)).1 (hux i ▸ hvy j ▸ hd i j hij))
      fun i => (meetsOnce_iff_crossesOnce hC' (hx i) (hy i)).1
        ((((hm i).of_range_eq (hux i)).symm.of_range_eq (hvy i)).symm), ha, hb⟩

/-- For a surface in space with a bicollar, two families of subsets are the cores of a diagonal
system exactly when they are the curves of an official standard splitting with this bicollar. -/
theorem exists_diagonalSystem_iff_isStandardSplitting {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    {C : F × ℝ → EuclideanSpace ℝ (Fin 3)} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hg : HasGenus h g)
    (hC : Manifold.IsBicollarBounding (𝓡 2) (𝓡 3) C {x | 0 < h x})
    {o : Manifold.Orientation (𝓡 2) F}
    (ho : (o.prod Manifold.lineOrientation).Preserves (Manifold.Orientation.euclidean 3) C)
    (A B : Fin g → Set (EuclideanSpace ℝ (Fin 3))) :
    (∃ D : DiagonalSystem h g, (∀ i, (D.a i).core = A i) ∧ ∀ i, (D.b i).core = B i) ↔
      ∃ α β : Fin g → Circle → F, Heegaard.IsStandardSplitting g o C {x | 0 < h x} α β ∧
        (∀ i, (range fun z => C (α i z, 0)) = A i) ∧ ∀ i, (range fun z => C (β i z, 0)) = B i := by
  have hcl : (closure {x | 0 < h x})ᶜ = {x | h x < 0} := by
    rw [closure_eq_self_union_frontier, frontier_pos hh hreg]
    ext x
    rw [mem_compl_iff, mem_union, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, eq_comm,
      ← le_iff_lt_or_eq, not_le]
  rw [exists_diagonalSystem_iff hh hreg hg hC]
  constructor
  · rintro ⟨⟨α, β, hd, hα, hβ⟩, hA, hB⟩
    refine ⟨α, β, ⟨?_, hC, ho, hd, ?_, ?_⟩, hα, hβ⟩
    · have he : IsEmbedding fun p : F => C (p, 0) :=
        (IsLocalHomeomorph.isOpenEmbedding_of_injective hC.1.isLocalHomeomorph
          hC.2.1).isEmbedding.comp (isEmbedding_graph continuous_const)
      have hr : range (fun p : F => C (p, 0)) = {x | h x = 0} := by
        rw [← frontier_pos hh hreg, hC.2.2.2.1, prod_singleton, image_image, image_univ]
      exact Surface.IsOfType.of_homeomorph hg
        ((Homeomorph.setCongr hr).symm.trans he.toHomeomorph.symm)
    · rwa [funext hα]
    · rwa [funext hβ, hcl]
  · rintro ⟨α, β, hs, hα, hβ⟩
    refine ⟨⟨α, β, hs.isGeometricallyDual, hα, hβ⟩, ?_, ?_⟩
    · rw [← (funext hα : _ = A)]
      exact hs.boundDisjointDiscsIn
    · rw [← (funext hβ : _ = B), ← hcl]
      exact hs.boundDisjointDiscsIn_compl

/-- **Standard splittings of space.**  For every function on space whose zero set is a regular
surface of genus `g`, two families of subsets are the cores of a diagonal system exactly when they
are the two families of curves of an official standard splitting of genus `g` that bounds the
positive side. -/
theorem exists_diagonalSystem_iff_exists_splitting {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hg : HasGenus h g) (A B : Fin g → Set (EuclideanSpace ℝ (Fin 3))) :
    (∃ D : DiagonalSystem h g, (∀ i, (D.a i).core = A i) ∧ ∀ i, (D.b i).core = B i) ↔
      ∃ (S : Canon.ClosedOrientedManifold 2) (C : S.carrier × ℝ → EuclideanSpace ℝ (Fin 3))
        (α β : Fin g → Circle → S.carrier),
        Heegaard.IsStandardSplitting g (.ofOther S.orientation) C {x | 0 < h x} α β ∧
          (∀ i, (range fun z => C (α i z, 0)) = A i) ∧
            ∀ i, (range fun z => C (β i z, 0)) = B i := by
  constructor
  · intro hD
    obtain ⟨S, C, hC, ho⟩ := exists_isBicollarBounding hh hreg
      (isCompact_iff_compactSpace.2 hg.compactSpace)
    exact ⟨S, C, (exists_diagonalSystem_iff_isStandardSplitting hh hreg hg hC ho A B).1 hD⟩
  · rintro ⟨S, C, α, β, hs, hA, hB⟩
    exact (exists_diagonalSystem_iff_isStandardSplitting hh hreg hg hs.isBicollarBounding
      hs.preserves A B).2 ⟨α, β, hs, hA, hB⟩

end Published2.Links.Heegaard

end
