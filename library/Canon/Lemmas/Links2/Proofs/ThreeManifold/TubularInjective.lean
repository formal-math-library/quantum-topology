/-
Injectivity on fundamental groups of a surface and of the boundary of its interval bundle.
-/
import Canon.Lemmas.Manifold3.CircleMapBoundary
import Canon.Lemmas.Manifold3.TubularBoundarySheets
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Manifold3.BoundaryIncompressible
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A surface and the boundary of its interval bundle

Let `D` be the boundary of a tubular neighbourhood of a surface `S` of a 3-manifold, which covers
`S` twice. A path of `D` between the two points over one point of `S` stands for a loop that crosses
`S` once, so the loop of `S` below it is not null-homotopic in the manifold: collapsing all but the
open neighbourhood maps the manifold to a real projective space, where this loop lifts to a path
between antipodal points. So `S` is injective on fundamental groups exactly when `D` is, and the
same holds for boundary incompressibility in the form with paths.

## Main statements

* `Published2.Links.ThreeManifold.end_eq_of_homotopic_foot`: paths of `D` from one point with
  feet homotopic in the manifold have the same end.
* `Published2.Links.ThreeManifold.isPi1Injective_iff_of_isTubularBoundary`: injectivity on
  fundamental groups.
* `Published2.Links.ThreeManifold.isBoundaryIncompressibleRel_iff_of_isTubularBoundary`: boundary
  incompressibility for paths.
-/

noncomputable section

open Set Topology unitInterval BoundedContinuousFunction Metric
open Manifold3 Manifold3.TubularBoundary

namespace Published2.Links.ThreeManifold

variable {M : Type*} [TopologicalSpace M] {S D : Set M} {τ : D → D} {h : D × I → M}

/-- Two paths of a tubular boundary that start at the same point and whose feet are homotopic in the
manifold, with fixed end points, have the same end. -/
theorem end_eq_of_homotopic_foot [T3Space M] [SecondCountableTopology M] (hτ : Continuous τ)
    (hfix : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h) (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hfr : frontier (range h) = D) {x y z : D} (α : Path x y) (β : Path x z)
    (hαβ : (⟨fun t => h (α t, 0), by fun_prop⟩ : C(I, M)).HomotopicRel
      ⟨fun t => h (β t, 0), by fun_prop⟩ {0, 1}) : y = z := by
  classical
  obtain ⟨κ, hκ⟩ := TopologicalSpace.exists_embedding_l_infty M
  -- the classifying vectors on the segments
  let φ : D → ℕ →ᵇ ℝ := fun x => κ x - κ (τ x)
  have hκc := hκ.continuous
  have hφc : Continuous φ := by fun_prop
  have hφτ : ∀ x, φ (τ x) = -φ x := fun x => by simp [φ, tau_tau hfix hinj]
  have hφ0 : ∀ x, φ x ≠ 0 := fun x e => hfix x (Subtype.ext (hκ.injective (sub_eq_zero.1 e)).symm)
  let w : D × I → (ℕ →ᵇ ℝ) × ℝ := fun p => ((1 - (p.2 : ℝ)) • φ p.1, (p.2 : ℝ))
  have hw0 : ∀ p, w p ≠ 0 := fun p e => by
    have e2 : (p.2 : ℝ) = 0 := congrArg Prod.snd e
    have e1 : (1 - (p.2 : ℝ)) • φ p.1 = 0 := congrArg Prod.fst e
    rw [e2, sub_zero, one_smul] at e1
    exact hφ0 _ e1
  let u : D × I → sphere (0 : (ℕ →ᵇ ℝ) × ℝ) 1 := fun p =>
    ⟨‖w p‖⁻¹ • w p, by simp [norm_smul, norm_ne_zero_iff.2 (hw0 p)]⟩
  have huc : Continuous u := Continuous.subtype_mk
    (((continuous_norm.comp (by fun_prop : Continuous w)).inv₀ fun p =>
      norm_ne_zero_iff.2 (hw0 p)).smul (by fun_prop)) _
  have huτ : ∀ x, u (τ x, 0) = -u (x, 0) := fun x => by
    have hwτ : w (τ x, 0) = -w (x, 0) := by simp [w, hφτ]
    exact Subtype.ext (show ‖w (τ x, 0)‖⁻¹ • w (τ x, 0) = -(‖w (x, 0)‖⁻¹ • w (x, 0)) by
      rw [hwτ, norm_neg, smul_neg])
  -- the projective space
  let rel : Setoid (sphere (0 : (ℕ →ᵇ ℝ) × ℝ) 1) :=
    { r := fun a b => b = a ∨ b = -a
      iseqv :=
        ⟨fun a => Or.inl rfl, fun {a b} h' => h'.imp Eq.symm (fun e => by rw [e, neg_neg]),
          fun {a b c} h' h'' => by
            rcases h' with rfl | rfl <;> rcases h'' with rfl | rfl <;> simp⟩ }
  let q : sphere (0 : (ℕ →ᵇ ℝ) × ℝ) 1 → Quotient rel := Quotient.mk rel
  have hfib : ∀ a b, q a = q b ↔ b = a ∨ b = -a := fun a b => Quotient.eq
  have hcov := (Surface.isQuotientCoveringMap_of_antipodal
    (isQuotientMap_quotient_mk' (s := rel)) hfib).isCoveringMap
  have hqu : ∀ p p', h p = h p' → q (u p) = q (u p') := by
    rintro ⟨x, s⟩ ⟨y, t⟩ he
    obtain ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ := (hinj x y s t).1 he
    · rfl
    · exact (hfib _ _).2 (Or.inr (huτ x))
  let pole : sphere (0 : (ℕ →ᵇ ℝ) × ℝ) 1 := ⟨(0, 1), by simp [Prod.norm_def]⟩
  have hu1 : ∀ x, u (x, 1) = pole := fun x => Subtype.ext (by
    show ‖w (x, 1)‖⁻¹ • w (x, 1) = ((0, 1) : (ℕ →ᵇ ℝ) × ℝ)
    simp [w, Prod.norm_def])
  -- the map of the manifold
  let Φ : M → Quotient rel := fun p => if hp : ∃ z, h z = p then q (u hp.choose) else q pole
  have hΦh : ∀ z, Φ (h z) = q (u z) := fun z => by
    have hp : ∃ z', h z' = h z := ⟨z, rfl⟩
    simp only [Φ, dif_pos hp]
    exact hqu _ _ hp.choose_spec
  have hΦo : ∀ p ∈ (interior (range h))ᶜ, Φ p = q pole := fun p hp => by
    by_cases hN : p ∈ range h
    · have hpD : p ∈ D := hfr ▸ ⟨subset_closure hN, hp⟩
      rw [show p = h (⟨p, hpD⟩, 1) from (h1 ⟨p, hpD⟩).symm, hΦh, hu1]
    · exact dif_neg hN
  have hΦc : Continuous Φ := by
    have hcover : range h ∪ (interior (range h))ᶜ = univ := eq_univ_of_forall fun p =>
      (em (p ∈ interior (range h))).imp (fun hp => interior_subset hp) id
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hΦo) hcl.isClosed_range
      isOpen_interior.isClosed_compl
    have hπ : IsQuotientMap (rangeFactorization h) :=
      (hcl.codRestrict _).isQuotientMap (hh.subtype_mk _) rangeFactorization_surjective
    rw [continuousOn_iff_continuous_domRestrict, hπ.continuous_iff,
      show (range h).domRestrict Φ ∘ rangeFactorization h = fun z => q (u z) from
        funext fun z => hΦh z]
    exact continuous_quotient_mk'.comp huc
  -- the two lifts
  let A : C(I, sphere (0 : (ℕ →ᵇ ℝ) × ℝ) 1) := ⟨fun t => u (α t, 0), by fun_prop⟩
  let B : C(I, sphere (0 : (ℕ →ᵇ ℝ) × ℝ) 1) := ⟨fun t => u (β t, 0), by fun_prop⟩
  let a : C(I, Quotient rel) := ⟨fun t => Φ (h (α t, 0)), by fun_prop⟩
  let b : C(I, Quotient rel) := ⟨fun t => Φ (h (β t, 0)), by fun_prop⟩
  have ha : a 0 = q (u (x, 0)) := by simp [a, hΦh]
  have hb : b 0 = q (u (x, 0)) := by simp [b, hΦh]
  have hend : hcov.liftPath a (u (x, 0)) ha 1 = hcov.liftPath b (u (x, 0)) hb 1 :=
    hcov.liftPath_apply_one_eq_of_homotopicRel (hαβ.comp_continuousMap ⟨Φ, hΦc⟩) _ ha hb
  rw [← (hcov.eq_liftPath_iff' (Γ := A) ha).2 ⟨funext fun t => (hΦh (α t, 0)).symm, by simp [A]⟩,
    ← (hcov.eq_liftPath_iff' (Γ := B) hb).2
      ⟨funext fun t => (hΦh (β t, 0)).symm, by simp [B]⟩] at hend
  have hyz : u (y, 0) = u (z, 0) := by simpa [A, B] using hend
  obtain ⟨H⟩ := hαβ
  have hfoot : h (y, 0) = h (z, 0) := by
    simpa using (H.eq_fst 0 (Or.inr rfl)).symm.trans (H.eq_snd 0 (Or.inr rfl))
  rcases ((hinj y z 0 0).1 hfoot).2 with e | ⟨-, rfl⟩
  · exact e
  · rw [huτ] at hyz
    have h2 : (2 : ℝ) • (u (y, 0) : (ℕ →ᵇ ℝ) × ℝ) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 (congrArg Subtype.val hyz :)
    exact absurd ((smul_eq_zero.1 h2).resolve_left two_ne_zero) (ne_zero_of_mem_unit_sphere _)

/-- The segments of a tubular boundary carry the foot of a path to the path. -/
theorem homotopic_of_homotopic_foot (hh : Continuous h) (h1 : ∀ x, h (x, 1) = x)
    (hS : range (fun x => h (x, 0)) = S) {x y : D} {α : Path x y}
    {β : Path (proj h hS x : M) (proj h hS y : M)}
    (hαβ : ((α.map (continuous_proj hh hS)).map continuous_subtype_val).Homotopic β) :
    (α.map continuous_subtype_val).Homotopic
      (((segmentPath hh h1 hS x).trans β).trans (segmentPath hh h1 hS y).symm) := by
  let F : ContinuousMap.Homotopy (⟨Subtype.val, continuous_subtype_val⟩ : C(D, M))
      ⟨fun z => h (z, 0), by fun_prop⟩ :=
    { toFun := fun q => h (q.2, σ q.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp [h1]
      map_one_left := fun z => by simp }
  have e : (Path.Homotopic.Quotient.mk (α.map continuous_subtype_val)).trans
      (Path.Homotopic.Quotient.mk (segmentPath hh h1 hS y)) =
      (Path.Homotopic.Quotient.mk (segmentPath hh h1 hS x)).trans (Path.Homotopic.Quotient.mk
        ((α.map (continuous_proj hh hS)).map continuous_subtype_val)) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq]
    exact Path.Homotopic.map_trans_evalAt F α
  rw [Path.Homotopic.Quotient.eq.2 hαβ] at e
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, ← e,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- A path of a surface lifts to its tubular boundary, from any point over its start. -/
theorem exists_path_over [T2Space M] (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x) (hh : Continuous h)
    (hcl : IsClosedMap h)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) {s s' : S} (γ : Path s s') {x : D}
    (hx : proj h hS x = s) :
    ∃ (y : D) (α : Path x y), ∀ t, proj h hS (α t) = γ t := by
  have hcov := isCoveringMap_proj_of_t2Space hτ hfix hh hcl hinj hS
  have h₀ : γ.toContinuousMap 0 = proj h hS x := γ.source.trans hx.symm
  exact ⟨_, ⟨hcov.liftPath γ x h₀, hcov.liftPath_zero _ x h₀, rfl⟩,
    fun t => congrFun (hcov.liftPath_lifts γ x h₀) t⟩

/-- **A surface is injective on fundamental groups exactly when the boundary of its interval bundle
is.** -/
theorem isPi1Injective_iff_of_isTubularBoundary [T3Space M] [SecondCountableTopology M]
    (hSD : IsTubularBoundary S D) : IsPi1Injective S ↔ IsPi1Injective D := by
  refine ⟨isPi1Injective hSD, fun hD => ?_⟩
  obtain ⟨τ, h, hτ, hfix, hh, hcl, h1, hinj, hS, hfr, -⟩ := hSD
  intro s a b hab
  induction a using Path.Homotopic.Quotient.ind with
  | mk γ =>
  induction b using Path.Homotopic.Quotient.ind with
  | mk δ =>
  obtain ⟨x, hx⟩ := surjective_proj hS s
  obtain ⟨y, α, hα⟩ := exists_path_over hτ hfix hh hcl hinj hS γ hx
  obtain ⟨z, β, hβ⟩ := exists_path_over hτ hfix hh hcl hinj hS δ hx
  have hγδ : (γ.map continuous_subtype_val).toContinuousMap.HomotopicRel
      (δ.map continuous_subtype_val).toContinuousMap {0, 1} := Path.Homotopic.Quotient.eq.1 hab
  have hfeet : (⟨fun t => h (α t, 0), by fun_prop⟩ : C(I, M)).HomotopicRel
      ⟨fun t => h (β t, 0), by fun_prop⟩ {0, 1} := by
    convert hγδ using 1
    · exact ContinuousMap.ext fun t => congrArg Subtype.val (hα t)
    · exact ContinuousMap.ext fun t => congrArg Subtype.val (hβ t)
  obtain rfl := end_eq_of_homotopic_foot hτ hfix hh hcl h1 hinj hfr α β hfeet
  have hαβ : α.Homotopic β := hD.homotopic_of_map_homotopic
    ((homotopic_of_homotopic_foot hh h1 hS (β := (β.map (continuous_proj hh hS)).map
      continuous_subtype_val) hfeet).trans
        (homotopic_of_homotopic_foot hh h1 hS (Path.Homotopic.refl _)).symm)
  refine Path.Homotopic.Quotient.eq.2 ?_
  have hp : (α.map (continuous_proj hh hS)).toContinuousMap.HomotopicRel
      (β.map (continuous_proj hh hS)).toContinuousMap {0, 1} := hαβ.map ⟨_, continuous_proj hh hS⟩
  rwa [show (α.map (continuous_proj hh hS)).toContinuousMap = γ.toContinuousMap from
    ContinuousMap.ext hα, show (β.map (continuous_proj hh hS)).toContinuousMap = δ.toContinuousMap
      from ContinuousMap.ext hβ] at hp

/-- **A proper surface is boundary incompressible for paths exactly when the boundary of its
interval bundle is.** -/
theorem isBoundaryIncompressibleRel_iff_of_isTubularBoundary [T2Space M]
    (hSp : TopManifold.IsProperSubmanifold 3 2 S) (hDp : TopManifold.IsProperSubmanifold 3 2 D)
    (hSD : IsTubularBoundary S D) :
    IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S ↔
      IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) D := by
  obtain ⟨τ, h, hτ, hfix, hh, hcl, h1, hinj, hS, hfr, -⟩ := hSD
  have hb := coe_mem_boundary_iff hSp hDp hτ hfix hh hcl hinj hS
  have hseg : ∀ x : D, (x : M) ∈ TopManifold.boundary 3 M →
      range (segmentPath hh h1 hS x) ⊆ TopManifold.boundary 3 M := fun x hx => by
    rintro _ ⟨t, rfl⟩
    exact segment_mem_boundary hSp hDp hτ hfix hh hcl h1 hinj hS hfr hx (σ t)
  constructor
  · intro hI x y α hx hy ⟨β, hβ, hαβ⟩
    obtain ⟨γ, hγ, hαγ⟩ := hI _ _ (α.map (continuous_proj hh hS)) ((hb x).1 hx) ((hb y).1 hy)
      ⟨_, by
        rw [Path.trans_range, Path.trans_range, Path.symm_range]
        exact union_subset (union_subset (hseg x hx) hβ) (hseg y hy),
        homotopic_foot hh h1 hS hαβ⟩
    have hcov := isCoveringMap_proj_of_t2Space hτ hfix hh hcl hinj hS
    have hrel : (α.map hcov.continuous).toContinuousMap.HomotopicRel γ.toContinuousMap {0, 1} := hαγ
    have hl := hcov.homotopicRel_liftPath hrel x (α.map hcov.continuous).source γ.source
    have hend := hcov.liftPath_apply_one_eq_of_homotopicRel hrel x
      (α.map hcov.continuous).source γ.source
    rw [← (hcov.eq_liftPath_iff' (Γ := α.toContinuousMap) (α.map hcov.continuous).source).2
      ⟨rfl, α.source⟩] at hl hend
    refine ⟨⟨hcov.liftPath γ x γ.source, hcov.liftPath_zero _ x γ.source,
      hend.symm.trans α.target⟩, fun t => (hb _).2 ?_, hl⟩
    have hΓ : h (hcov.liftPath γ x γ.source t, 0) = γ t :=
      congrArg Subtype.val (congrFun (hcov.liftPath_lifts γ x γ.source) t)
    exact hΓ ▸ hγ t
  · intro hI s s' γ hs hs' ⟨β, hβ, hγβ⟩
    obtain ⟨x, rfl⟩ := surjective_proj hS s
    obtain ⟨y, α, hα⟩ := exists_path_over hτ hfix hh hcl hinj hS γ rfl
    obtain rfl : proj h hS y = s' := by simpa using hα 1
    obtain rfl : α.map (continuous_proj hh hS) = γ := Path.ext (funext hα)
    have hx := (hb x).2 hs
    have hy := (hb y).2 hs'
    obtain ⟨δ, hδ, hαδ⟩ := hI x y α hx hy ⟨_, by
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      exact union_subset (union_subset (hseg x hx) hβ) (hseg y hy),
      homotopic_of_homotopic_foot hh h1 hS hγβ⟩
    exact ⟨δ.map (continuous_proj hh hS), fun t => (hb _).1 (hδ t),
      hαδ.map ⟨_, continuous_proj hh hS⟩⟩

end Published2.Links.ThreeManifold
