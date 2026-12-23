/-
A body cut into a ball lies in space.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.CurvesTransitive
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.BallCut
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Weak
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.AbsorbCollar
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.AnnulusLens
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.Caps
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.HandlebodyLens
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.InSpace
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.Plug
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.WeakBodyCurves

/-!
# A body cut into a ball lies in space

The body of a bordered diagram is cut into an open ball by a collar of its surface, discs at the
circles and annuli from the loops to the torus.  Close it by a handlebody, in which the circles and
the first loop run round the holes, and by a solid torus, in which the first axis bounds a disc.
Off the ball the closed manifold is then a lens, the handlebody with its holes filled by discs, and
a second lens glued to it along three sides, the solid torus with the second annulus.  Smooth
spheres near two such lenses bound balls, wherever they lie, so the body lies in space.

## Main results

* `FurtherProofs.NearSpheres.exists_closing`: the closed manifold.
* `FurtherProofs.NearSpheres.exists_injOn_of_isBallCut`: the body embeds in `ℝ³`.
-/

open Set Metric Function Topology TopManifold BorderedFloer FloerTheory.BorderedUniqueness
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.NearSpheres

/-- A doubly periodic parametrisation gives a torus. -/
theorem exists_torus {M : Type*} [TopologicalSpace M] {φ : ℝ × ℝ → M}
    (hφ : Continuous φ) (hφi : ∀ x y, φ x = φ y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ))) :
    ∃ T : C(Circle × Circle, M), Injective T ∧
      ∀ x, T (Circle.exp (2 * π * x.1), Circle.exp (2 * π * x.2)) = φ x := by
  let e : ℝ → Circle := fun t => Circle.exp (2 * π * t)
  have hs : Surjective e := fun u =>
    (Circle.exp_surjective u).imp' (· / (2 * π)) fun t ht => by
      show Circle.exp _ = u
      rw [mul_div_cancel₀ t (by positivity), ht]
  have he : IsOpenQuotientMap e := ⟨hs, by fun_prop,
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
      (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenMap⟩
  have hee : ∀ s t, e s = e t ↔ ∃ i : ℤ, s = t + i := fun s t =>
    Circle.exp_eq_exp.trans (exists_congr fun i => by
      rw [show 2 * π * t + (i : ℝ) * (2 * π) = 2 * π * (t + i) by ring]
      exact mul_right_inj' Real.two_pi_pos.ne')
  let q : C(ℝ × ℝ, Circle × Circle) := ⟨Prod.map e e, he.continuous.prodMap he.continuous⟩
  have hq : IsQuotientMap q := (he.prodMap he).isQuotientMap
  have hfac : ∀ x y, q x = q y ↔ φ x = φ y := fun x y => by
    rw [hφi, Prod.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ => ((hee _ _).1 h1).elim fun i hi => ((hee _ _).1 h2).elim fun j hj =>
      ⟨i, j, Prod.ext hi hj⟩, fun ⟨i, j, h⟩ => ⟨(hee _ _).2 ⟨i, congrArg Prod.fst h⟩,
        (hee _ _).2 ⟨j, congrArg Prod.snd h⟩⟩⟩
  have hT : ∀ x, hq.lift ⟨φ, hφ⟩ (fun x y h => (hfac x y).1 h) (q x) = φ x := fun x =>
    DFunLike.congr_fun (hq.lift_comp ⟨φ, hφ⟩ fun x y h => (hfac x y).1 h) x
  refine ⟨hq.lift ⟨φ, hφ⟩ fun x y h => (hfac x y).1 h, fun a b h => ?_, hT⟩
  obtain ⟨x, rfl⟩ := hq.surjective a
  obtain ⟨y, rfl⟩ := hq.surjective b
  rw [hT, hT] at h
  exact (hfac x y).2 h

/-- **A handlebody for a system of curves**: a closed surface is the boundary of a handlebody, any
curves that do not separate it being the circles round the holes. -/
theorem exists_handlebody {S : Type*} [TopologicalSpace S] {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    {c : Fin g → Set S} (hc : ∀ k, Surface.IsSimpleClosedCurve (c k))
    (hd : Pairwise (Disjoint on c)) (hconn : IsConnected (⋃ k, c k)ᶜ) :
    ∃ i : S → Manifold3.smoothHandlebody g, IsEmbedding i ∧
      range i = boundary 3 (Manifold3.smoothHandlebody g) ∧ ∀ k, i '' c k =
        {q | q.1 2 = 0 ∧ Surface.StandardModel.hole g k (q.1 0) (q.1 1) = 0} := by
  obtain ⟨e₀⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard hS
  obtain ⟨e, he⟩ := hS.exists_homeomorph_image_eq_of_cutCurves (.of_homeomorph hS e₀) hc hd hconn
    Export.HoleCircles.isSimpleClosedCurve_circle Export.HoleCircles.pairwise_disjoint
    (isConnected_iff_connectedSpace.2 (Export.HoleCircles.isOfType_compl_iUnion g).connectedSpace)
  have hsub := Surface.StandardSolid.standard_subset_solid g
  refine ⟨fun p => inclusion hsub (e p), (IsEmbedding.inclusion hsub).comp e.isEmbedding, ?_,
    fun k => ?_⟩
  · rw [Surface.StandardSolid.boundary_solid]
    exact Subset.antisymm (range_subset_iff.2 fun p => (e p).2) fun q hq =>
      ⟨e.symm ⟨q, hq⟩, Subtype.ext (by simp)⟩
  · rw [← image_image (inclusion hsub), he k]
    refine Subset.antisymm (image_subset_iff.2 fun q hq => hq) fun q hq => ?_
    refine ⟨⟨q, ?_⟩, hq, rfl⟩
    show q.1 2 ^ 2 = Surface.StandardModel.profile g (q.1 0) (q.1 1)
    rw [hq.1, Surface.StandardModel.profile_eq_zero_iff.2 (.inr ⟨k, hq.2⟩), zero_pow two_ne_zero]

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} {bd W S B : Set M} {φ : ℝ × ℝ → M}
  {a : Fin n → Circle → M} {l : Fin 2 → Circle → M} {K : C(↥S × Icc (0 : ℝ) 1, M)}
  {D : Fin n → C(closedBall (0 : ℂ) 1, M)} {G : Fin 2 → C(Circle × Icc (0 : ℝ) 1, M)}

/-- **The closing.** A handlebody and a solid torus close the body, and off the ball the closed
manifold is made of two lenses. -/
theorem exists_closing (hφ : IsBorderedStructure bd φ) (h : IsBallCut bd φ W S B a l K D G)
    (hw : IsWeakCompressionBody bd φ n W S a l)
    (hconn : IsConnected (S \ ((⋃ i, range (a i)) ∪ range (l 0)))) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ConnectedSpace N), IsClosedManifold 3 N ∧
      ∃ w : C(W, N), Injective w ∧ range w ≠ univ ∧ ∃ (ρ σ : ℂ → ℝ) (F Θ : ℂ × ℝ → N),
        Continuous ρ ∧ (∀ p, 0 ≤ ρ p) ∧ Continuous σ ∧ (∀ p, 0 ≤ σ p) ∧
        ContinuousOn F (lens (Icc 0 1 ×ℂ Icc 0 1) ρ) ∧ InjOn F (lens (Icc 0 1 ×ℂ Icc 0 1) ρ) ∧
        ContinuousOn Θ (lens (Icc 0 1 ×ℂ Icc 0 1) σ) ∧
        InjOn Θ {q ∈ lens (Icc 0 1 ×ℂ Icc 0 1) σ | q.1.re ≠ 0 ∧ q.1.im ≠ 0 ∧ q.1.im ≠ 1} ∧
        (∀ q ∈ lens (Icc 0 1 ×ℂ Icc 0 1) σ, Θ q ∈ F '' lens (Icc 0 1 ×ℂ Icc 0 1) ρ ↔
          q.1.re = 0 ∨ q.1.im = 0 ∨ q.1.im = 1) ∧
        (w '' (Subtype.val ⁻¹' B))ᶜ =
          F '' lens (Icc 0 1 ×ℂ Icc 0 1) ρ ∪ Θ '' lens (Icc 0 1 ×ℂ Icc 0 1) σ := by
  have : CompactSpace W := isCompact_iff_compactSpace.1 hw.isCompact
  have : ConnectedSpace W := isConnected_iff_connectedSpace.1 hw.isConnected
  have : CompactSpace S := hw.isOfType.compactSpace
  have : Nonempty S := hw.isOfType.nonempty
  obtain ⟨T, hT, hTφ⟩ := exists_torus hφ.continuous hφ.apply_eq_iff
  have hexp : Surjective fun t : ℝ => Circle.exp (2 * π * t) := fun u =>
    (Circle.exp_surjective u).imp' (· / (2 * π)) fun t ht => by
      show Circle.exp _ = u
      rw [mul_div_cancel₀ t (by positivity), ht]
  have hTr : range T = bd := by
    rw [← hφ.range_eq]
    refine Subset.antisymm ?_ (range_subset_iff.2 fun x => ⟨_, hTφ x⟩)
    rintro _ ⟨⟨u, v⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hexp u
    obtain ⟨y, rfl⟩ := hexp v
    exact ⟨(x, y), (hTφ (x, y)).symm⟩
  have hbW : bd ⊆ W := fun x hx => (h.mem_sdiff.2.1 hx).1
  let s : S → W := inclusion hw.subset
  let t : Circle × Circle → W := fun z => ⟨T z, hbW (hTr ▸ mem_range_self z)⟩
  have ht : Continuous t := T.continuous.subtype_mk _
  -- the curves on the surface
  let b : Fin (n + 1) → Circle → M := Fin.cons (l 0) a
  have hb : ∀ k, IsEmbedding (b k) ∧ range (b k) ⊆ S :=
    Fin.cases (hw.curve_isEmbedding.2 0) hw.curve_isEmbedding.1
  have hbd : Pairwise fun k m => Disjoint (range (b k)) (range (b m)) := by
    intro k m hkm
    induction k using Fin.cases with
    | zero =>
      induction m using Fin.cases with
      | zero => exact absurd rfl hkm
      | succ m => exact (hw.curve_disjoint.2.1 m 0).symm
    | succ k =>
      induction m using Fin.cases with
      | zero => exact hw.curve_disjoint.2.1 k 0
      | succ m => exact hw.curve_disjoint.1 fun e => hkm (congrArg Fin.succ e)
  let β : ∀ k, Circle → S := fun k u => ⟨b k u, (hb k).2 (mem_range_self u)⟩
  have hβ : ∀ k, IsEmbedding (β k) := fun k => (hb k).1.codRestrict _ _
  obtain ⟨i, hi, hir, hic⟩ := exists_handlebody hw.isOfType (c := fun k => range (β k))
    (fun k => ⟨β k, hβ k, rfl⟩)
    (fun k m hkm => disjoint_left.2 fun p ⟨u, hu⟩ ⟨u', hu'⟩ => disjoint_left.1 (hbd hkm)
      ⟨u, congrArg Subtype.val hu⟩ ⟨u', congrArg Subtype.val hu'⟩) (by
    have himg : Subtype.val '' (⋃ k, range (β k))ᶜ = S \ ((⋃ i, range (a i)) ∪ range (l 0)) := by
      have hu : Subtype.val '' (⋃ k, range (β k)) = (⋃ i, range (a i)) ∪ range (l 0) := by
        rw [image_iUnion, union_comm]
        have : ∀ k, Subtype.val '' range (β k) = range (b k) := fun k => by rw [← range_comp]; rfl
        simp_rw [this]
        refine Subset.antisymm (iUnion_subset (Fin.cases subset_union_left fun k =>
          subset_union_of_subset_right (subset_iUnion (fun k => range (a k)) k) _)) ?_
        exact union_subset (subset_iUnion (fun k => range (b k)) 0)
          (iUnion_subset fun k => subset_iUnion (fun k => range (b k)) k.succ)
      rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe, hu]
    rw [← himg] at hconn
    exact ⟨hconn.1.of_image, IsInducing.subtypeVal.isPreconnected_image.1 hconn.2⟩)
  have := Surface.StandardSolid.compactSpace_solid (n + 1)
  have := Surface.StandardSolid.pathConnectedSpace_solid (n + 1)
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)
  -- the solid torus
  let d : Circle → closedBall (0 : ℂ) 1 := fun u =>
    ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hdc : Continuous d := by fun_prop
  have hd : IsEmbedding d := (hdc.isClosedEmbedding fun u u' huu' =>
    Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) huu')).isEmbedding
  have hdr : range d = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := Subset.antisymm
    (range_subset_iff.2 Circle.norm_coe) fun z hz =>
      ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
  let j : Circle × Circle → closedBall (0 : ℂ) 1 × Circle := fun z => (d z.2, z.1)
  have hj : IsEmbedding j := (hd.prodMap .id).comp (Homeomorph.prodComm _ _).isEmbedding
  have hjr : range j = boundary 3 (closedBall (0 : ℂ) 1 × Circle) := by
    rw [boundary_solidTorus]
    refine Subset.antisymm (range_subset_iff.2 fun z => Circle.norm_coe z.2) fun z hz => ?_
    obtain ⟨u, hu⟩ := hdr.ge hz
    exact ⟨(z.2, u), Prod.ext hu rfl⟩
  obtain ⟨N, tN, cN, hN, w, x, v, hwi, hxi, hvi, hcov, hwx, hwv, hxv⟩ :=
    exists_isClosedManifold_of_caps (s := s) (t := t) (i := i) (j := j) hw.isTopologicalManifold
      (Surface.StandardSolid.isTopologicalManifold_solid (n + 1)) isTopologicalManifold_solidTorus
      (IsEmbedding.inclusion hw.subset) (ht.isClosedEmbedding fun z z' hz =>
        hT (congrArg Subtype.val hz)).isEmbedding (disjoint_left.2 fun p ⟨q, hq⟩ ⟨z, hz⟩ =>
          disjoint_left.1 hw.disjoint_boundary q.2 (by
            rw [← hTr]; exact ⟨z, congrArg Subtype.val (hz.trans hq.symm)⟩)) (by
        refine Subtype.val_injective.image_injective ?_
        rw [image_union, ← range_comp, ← range_comp, hw.boundary_eq, ← hTr]
        exact congrArg (· ∪ _) Subtype.range_coe) hi hir hj hjr
  have : T2Space N := hN.2.1
  -- the caps meet the body in the surface and in the torus
  have hWx : ∀ p, w p ∈ range x → (p : M) ∈ S := fun p ⟨q, hq⟩ => by
    obtain ⟨y, rfl, -⟩ := (hwx p q).1 hq.symm
    exact y.2
  have hWv : ∀ p z u, w p = v (z, u) → ∃ u' : Circle, p = t (u, u') ∧ z = d u' := fun p z u hp => by
    obtain ⟨y, rfl, hy⟩ := (hwv p _).1 hp
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hy
    exact ⟨y.2, rfl, rfl⟩
  have htv : ∀ u u', w (t (u, u')) = v (d u', u) := fun u u' => (hwv _ _).2 ⟨(u, u'), rfl, rfl⟩
  have htb : ∀ z, (t z : M) ∈ bd := fun z => hTr ▸ mem_range_self z
  have hWb : ∀ p, w p ∈ range v → (p : M) ∈ bd := fun p ⟨q, hq⟩ => by
    obtain ⟨u', rfl, -⟩ := hWv p q.1 q.2 hq.symm
    exact htb _
  -- the collar, the discs and the annuli
  let κ : C(S × Icc (0 : ℝ) 1, N) :=
    w.comp ⟨fun p => ⟨K p, (h.mem_sdiff.1 p).1⟩, K.continuous.subtype_mk _⟩
  let δ : Fin n → C(closedBall (0 : ℂ) 1, N) := fun k =>
    w.comp ⟨fun z => ⟨D k z, (h.mem_sdiff.2.2.1 k z).1⟩, (D k).continuous.subtype_mk _⟩
  let γ : Fin 2 → C(Circle × Icc (0 : ℝ) 1, N) := fun s =>
    w.comp ⟨fun p => ⟨G s p, (h.mem_sdiff.2.2.2 s p).1⟩, (G s).continuous.subtype_mk _⟩
  let μ : C(closedBall (0 : ℂ) 1, N) := v.comp ⟨fun z => (z, 1), by fun_prop⟩
  have hκ : Injective κ := hwi.comp fun p q hpq =>
    h.collar_isEmbedding.injective (congrArg Subtype.val hpq)
  have hδ : ∀ k, Injective (δ k) := fun k => hwi.comp fun p q hpq =>
    (h.disc_isEmbedding k).1.injective (congrArg Subtype.val hpq)
  have hγ : ∀ s, Injective (γ s) := fun s => hwi.comp fun p q hpq =>
    (h.annulus_isEmbedding s).injective (congrArg Subtype.val hpq)
  have hμ : Injective μ := hvi.comp fun z z' hz => congrArg Prod.fst hz
  have hK1 : ∀ p : S, K (p, 1) = p := h.collar_one
  have hKS : ∀ p, (K p : M) ∈ S → p.2 = 1 := fun p hp => by
    have := h.collar_isEmbedding.injective (hK1 ⟨K p, hp⟩)
    exact (congrArg Prod.snd this).symm
  obtain ⟨y, hyi, hyr, hy0⟩ := exists_absorb_collar
    (Surface.StandardSolid.isTopologicalManifold_solid (n + 1)) hi hir x hxi κ hκ
    (fun p => (hwx _ _).2 ⟨p, Subtype.ext (hK1 p).symm, rfl⟩) fun p r hp => hKS _ (hWx _ hp)
  -- the disc at the first loop
  have hγμ : ∀ u, γ 0 (u, 1) = μ (d u) := fun u => by
    obtain ⟨r, rfl⟩ := hexp u
    refine (congrArg w (Subtype.ext ?_)).trans (htv 1 _)
    refine (h.annulus_one 0 r).trans ((hTφ (0, r)).symm.trans ?_)
    simp [t]
  obtain ⟨E₀, hE₀i, hE₀r, hE₀⟩ := exists_absorb_collar isTopologicalManifold_complexClosedBall hd
    (hdr.trans boundary_complexClosedBall.symm) μ hμ (γ 0) (hγ 0) hγμ fun u r ⟨z, hz⟩ =>
        Subtype.ext ((h.annulus_boundary_iff 0 u r).1 (hWb _ ⟨_, hz⟩))
  let E : Fin (n + 1) → C(closedBall (0 : ℂ) 1, N) := Fin.cons E₀ δ
  have hrK : ∀ p, w p ∈ range x ∪ range κ → (p : M) ∈ range K := fun p hp => by
    rcases hp with hp | ⟨q, hq⟩
    · exact ⟨(⟨p, hWx p hp⟩, 1), hK1 _⟩
    · exact ⟨q, congrArg Subtype.val (hwi hq)⟩
  have hrv : ∀ z, v z ∉ range x ∪ range κ := fun z hz => by
    rcases hz with hz | ⟨q, hq⟩
    · exact disjoint_left.1 hxv hz (mem_range_self z)
    · exact disjoint_left.1 h.collar_boundary (mem_range_self q) (hWb _ ⟨z, hq.symm⟩)
  have hEb : ∀ k u, E k (d u) = κ (β k u, 0) := Fin.cases (fun u => (hE₀ u).trans
      (congrArg w (Subtype.ext (h.annulus_zero 0 u (β 0 u) rfl)))) fun k u =>
    congrArg w (Subtype.ext (h.disc_boundary k (d u) u rfl (β k.succ u) rfl))
  have hEK : ∀ k z, E k z ∈ range x ∪ range κ → ‖(z : ℂ)‖ = 1 := by
    refine Fin.cases (fun z hz => ?_) fun k z hz => (h.disc_mem_iff k z).1 (hrK _ hz)
    rcases hE₀r.le (mem_range_self z) with ⟨z', hz'⟩ | ⟨⟨u, r⟩, hu⟩
    · exact absurd (hz' ▸ hz) (hrv _)
    · obtain rfl : r = 0 := Subtype.ext ((h.annulus_mem_iff 0 u r).1 (hrK _ (hu ▸ hz)))
      rw [hE₀i (hu.symm.trans (hE₀ u).symm)]
      exact Circle.norm_coe u
  have hδv : ∀ k z q, δ k z ≠ v q := fun k z q hq =>
    disjoint_left.1 (h.disc_isEmbedding k).2 (mem_range_self z) (hWb _ ⟨q, hq.symm⟩)
  have hδγ : ∀ k z s q, δ k z ≠ γ s q := fun k z s q hq => disjoint_left.1
    (h.disc_disjoint.2 k s) (mem_range_self z) ⟨q, congrArg Subtype.val (hwi hq).symm⟩
  have hEE : Pairwise fun k m => Disjoint (range (E k)) (range (E m)) := by
    have h0 : ∀ k, Disjoint (range E₀) (range (δ k)) := fun k => by
      rw [hE₀r, disjoint_union_left, disjoint_right, disjoint_right]
      exact ⟨fun p ⟨z, hz⟩ ⟨z', hz'⟩ => hδv k z _ (hz.trans hz'.symm),
        fun p ⟨z, hz⟩ ⟨q, hq⟩ => hδγ k z 0 q (hz.trans hq.symm)⟩
    intro k m hkm
    induction k using Fin.cases with
    | zero =>
      induction m using Fin.cases with
      | zero => exact absurd rfl hkm
      | succ m => exact h0 m
    | succ k =>
      induction m using Fin.cases with
      | zero => exact (h0 k).symm
      | succ m =>
        refine disjoint_left.2 fun p ⟨z, hz⟩ ⟨z', hz'⟩ => disjoint_left.1 (h.disc_disjoint.1
          fun e => hkm (congrArg Fin.succ e)) (mem_range_self z) ⟨z', ?_⟩
        exact congrArg Subtype.val (hwi (hz'.trans hz.symm))
  obtain ⟨ρ, F, hρ, hρ0, hF, hFi, hFr⟩ := exists_lens_of_handlebody y hyi E
    (Fin.cases hE₀i hδ) hEE (fun k z => by
      rw [hyr]
      refine ⟨hEK k z, fun hz => ?_⟩
      obtain ⟨u, rfl⟩ := hdr.ge hz
      exact .inr ⟨_, (hEb k u).symm⟩) (fun k => by
      rw [← hic, ← hdr, ← range_comp, ← range_comp, ← range_comp]
      exact congrArg range (funext fun u => (hEb k u).trans (hy0 _).symm))
  have hP : F '' lens (Icc 0 1 ×ℂ Icc 0 1) ρ =
      range x ∪ range κ ∪ (range μ ∪ range (γ 0) ∪ ⋃ k, range (δ k)) := by
    rw [hFr, hyr, ← hE₀r]
    congr 1
    exact Subset.antisymm (iUnion_subset (Fin.cases subset_union_left fun k =>
      subset_union_of_subset_right (subset_iUnion (fun k => range (δ k)) k) _))
      (union_subset (subset_iUnion (fun k => range (E k)) 0)
        (iUnion_subset fun k => subset_iUnion (fun k => range (E k)) k.succ))
  obtain ⟨σ, Θ, hσ, hσ0, hΘ, hΘi, hΘr, hΘm⟩ := exists_lens_of_annulus v hvi (γ 1) (hγ 1)
    (fun u z hz => by
      obtain ⟨r, rfl⟩ := hexp u
      obtain rfl : z = d 1 := Subtype.ext hz
      refine (congrArg w (Subtype.ext ?_)).trans (htv _ 1)
      refine (h.annulus_one 1 r).trans ((hTφ (r, 0)).symm.trans ?_)
      simp [t]) fun u r hr => Subtype.ext ((h.annulus_boundary_iff 1 u r).1 (hWb _ hr))
  refine ⟨N, tN, cN, hN, w, hwi, fun hu => ?_, ρ, σ, F, Θ, hρ, hρ0, hσ, hσ0, hF, hFi, hΘ, hΘi,
    fun q hq => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hu.ge (mem_univ (v (⟨0, by simp⟩, 1)))
    obtain ⟨u, -, hu⟩ := hWv _ _ _ hp
    exact Circle.coe_ne_zero u (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) hu).symm
  · rw [hΘm q hq, hP]
    have hq' := hΘr.le (mem_image_of_mem Θ hq)
    generalize Θ q = p at hq'
    constructor
    · rintro (hp | ((⟨z, rfl⟩ | ⟨⟨u, r⟩, rfl⟩) | hp))
      · rcases hq' with ⟨z, rfl⟩ | ⟨⟨u, r⟩, rfl⟩
        · exact absurd hp (hrv z)
        · obtain rfl : r = 0 := Subtype.ext ((h.annulus_mem_iff 1 u r).1 (hrK _ hp))
          exact .inl ⟨u, rfl⟩
      · exact .inr (.inr ⟨z, rfl⟩)
      · rcases hq' with hv | ⟨⟨u', r'⟩, hu'⟩
        · obtain rfl : r = 1 := Subtype.ext ((h.annulus_boundary_iff 0 u r).1 (hWb _ hv))
          exact .inr (.inr ⟨d u, hγμ u⟩)
        · obtain ⟨rfl, rfl, rfl⟩ := (h.annulus_meet (u, r) (u', r')).1
            (congrArg Subtype.val (hwi hu'.symm))
          exact .inr (.inl ⟨r, hu'.symm⟩)
      · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hp
        rcases hq' with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact absurd hq.symm (hδv k z q)
        · exact absurd hq.symm (hδγ k z 1 q)
    · rintro (⟨u, rfl⟩ | ⟨r, rfl⟩ | ⟨z, rfl⟩)
      · exact .inl (.inr ⟨(⟨l 1 u, (hw.curve_isEmbedding.2 1).2 (mem_range_self u)⟩, 0),
          congrArg w (Subtype.ext (h.annulus_zero 1 u _ rfl).symm)⟩)
      · exact .inr (.inl (.inr ⟨(1, r),
          congrArg w (Subtype.ext ((h.annulus_meet (1, r) (1, r)).2 ⟨rfl, rfl, rfl⟩))⟩))
      · exact .inr (.inl (.inl ⟨z, rfl⟩))
  · rw [hP, hΘr]
    refine Subset.antisymm (fun p hp => ?_) ?_
    · rcases hcov.ge (mem_univ p) with (⟨q, rfl⟩ | hx) | hv
      · rcases h.sdiff_eq.le ⟨q.2, fun hB => hp ⟨q, hB, rfl⟩⟩ with ((⟨z, hz⟩ | hb) | hD) | hG
        · exact .inl (.inl (.inr ⟨z, congrArg w (Subtype.ext hz)⟩))
        · obtain ⟨z, hz⟩ := hTr.ge hb
          exact .inr (.inl ⟨_, (htv z.1 z.2).symm.trans (congrArg w (Subtype.ext hz))⟩)
        · obtain ⟨k, z, hz⟩ := mem_iUnion.1 hD
          exact .inl (.inr (.inr (mem_iUnion.2 ⟨k, z, congrArg w (Subtype.ext hz)⟩)))
        · rcases Fin.exists_fin_two.1 (mem_iUnion.1 hG) with ⟨z, hz⟩ | ⟨z, hz⟩
          · exact .inl (.inr (.inl (.inr ⟨z, congrArg w (Subtype.ext hz)⟩)))
          · exact .inr (.inr ⟨z, congrArg w (Subtype.ext hz)⟩)
      · exact .inl (.inl (.inl hx))
      · exact .inr (.inl hv)
    · rintro _ hp ⟨q, hq, rfl⟩
      suffices (q : M) ∈ W \ B from this.2 hq
      have hγq : ∀ s, w q ∈ range (γ s) → (q : M) ∈ W \ B := fun s ⟨z, hz⟩ =>
        (congrArg Subtype.val (hwi hz) : G s z = q) ▸ h.mem_sdiff.2.2.2 s z
      rcases hp with (hp | ((⟨z, hz⟩ | hp) | hp)) | (hp | hp)
      · obtain ⟨z, hz⟩ := hrK _ hp
        exact hz ▸ h.mem_sdiff.1 z
      · exact h.mem_sdiff.2.1 (hWb _ ⟨_, hz⟩)
      · exact hγq 0 hp
      · obtain ⟨k, z, hz⟩ := mem_iUnion.1 hp
        exact (congrArg Subtype.val (hwi hz) : D k z = q) ▸ h.mem_sdiff.2.2.1 k z
      · exact h.mem_sdiff.2.1 (hWb _ hp)
      · exact hγq 1 hp

/-- Spheres near an embedded union of two lenses bound balls, if the second meets the first in three
of its sides. -/
theorem ballsNear_range {X N : Type} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]
    {C : Set X} {ρ σ : ℂ → ℝ} {F Θ : ℂ × ℝ → X} (hρ : Continuous ρ) (hρ0 : ∀ p, 0 ≤ ρ p)
    (hσ : Continuous σ) (hσ0 : ∀ p, 0 ≤ σ p) (hF : ContinuousOn F (lens (Icc 0 1 ×ℂ Icc 0 1) ρ))
    (hFi : InjOn F (lens (Icc 0 1 ×ℂ Icc 0 1) ρ))
    (hΘ : ContinuousOn Θ (lens (Icc 0 1 ×ℂ Icc 0 1) σ))
    (hΘi : InjOn Θ {q ∈ lens (Icc 0 1 ×ℂ Icc 0 1) σ | q.1.re ≠ 0 ∧ q.1.im ≠ 0 ∧ q.1.im ≠ 1})
    (hΘF : ∀ q ∈ lens (Icc 0 1 ×ℂ Icc 0 1) σ, Θ q ∈ F '' lens (Icc 0 1 ×ℂ Icc 0 1) ρ ↔
      q.1.re = 0 ∨ q.1.im = 0 ∨ q.1.im = 1)
    (hC : C = F '' lens (Icc 0 1 ×ℂ Icc 0 1) ρ ∪ Θ '' lens (Icc 0 1 ×ℂ Icc 0 1) σ) (ι : C(C, N))
    (hι : Injective ι) : BallsNear (range ι) := by
  have hFC : MapsTo F (lens (Icc 0 1 ×ℂ Icc 0 1) ρ) C := fun q hq =>
    hC.ge (.inl (mem_image_of_mem F hq))
  have hΘC : MapsTo Θ (lens (Icc 0 1 ×ℂ Icc 0 1) σ) C := fun q hq =>
    hC.ge (.inr (mem_image_of_mem Θ hq))
  let f : X → N := extend Subtype.val ι fun _ =>
    ι ⟨F 0, hFC (by simp [lens, Complex.mem_reProdIm, hρ0])⟩
  have hf : ∀ p : C, f p = ι p := Subtype.val_injective.extend_apply _ _
  have hfc : ContinuousOn f C := continuousOn_iff_continuous_domRestrict.2
    (ι.continuous.congr fun p => (hf p).symm)
  have hfi : InjOn f C := fun p hp q hq hpq => Subtype.mk.inj
    (hι ((hf ⟨p, hp⟩).symm.trans (hpq.trans (hf ⟨q, hq⟩))))
  have hr : range ι = (f ∘ F) '' lens (Icc 0 1 ×ℂ Icc 0 1) ρ ∪
      (f ∘ Θ) '' lens (Icc 0 1 ×ℂ Icc 0 1) σ := by
    rw [image_comp, image_comp, ← image_union, ← hC, ← funext hf, range_comp' f, Subtype.range_coe]
  rw [hr]
  refine (ballsNear_image_lens hρ hρ0 (hfc.comp hF hFC) (hfi.comp hFi hFC)).union_lens
    ((isCompact_lens hρ).image_of_continuousOn (hfc.comp hF hFC)) hσ hσ0 (hfc.comp hΘ hΘC)
    (hfi.comp hΘi fun q hq => hΘC hq.1) fun q hq => ?_
  rw [← hΘF q hq, image_comp]
  exact hfi.mem_image_iff (image_subset_iff.2 hFC) (hΘC hq)

/-- **A body cut into a ball lies in space.** -/
theorem exists_injOn_of_isBallCut [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (h : IsBallCut ((𝓡∂ 3).boundary M) φ W S B a l K D G)
    (hw : IsWeakCompressionBody ((𝓡∂ 3).boundary M) φ n W S a l) :
    ∃ j : M → EuclideanSpace ℝ (Fin 3), ContinuousOn j W ∧ InjOn j W := by
  classical
  obtain ⟨X, tX, cX, hX, w, hwi, hwu, ρ, σ, F, Θ, hρ, hρ0, hσ, hσ0, hF, hFi, hΘ, hΘi, hΘF, hB⟩ :=
    exists_closing hφ h hw (isConnected_sdiff_of_isWeakCompressionBody hφ hw)
  have : CompactSpace W := isCompact_iff_compactSpace.1 hw.isCompact
  have : T2Space X := hX.2.1
  have hwe : IsClosedEmbedding w := w.continuous.isClosedEmbedding hwi
  have hK : IsClosed (w '' (Subtype.val ⁻¹' B))ᶜ := by
    rw [hB]
    exact ((isCompact_lens hρ).image_of_continuousOn hF).isClosed.union
      ((isCompact_lens hσ).image_of_continuousOn hΘ).isClosed
  obtain ⟨b⟩ : Nonempty (((w '' (Subtype.val ⁻¹' B))ᶜᶜ : Set X) ≃ₜ
      ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := h.nonempty_homeomorph.map fun e =>
    (Homeomorph.setCongr (compl_compl _)).trans <|
      (hwe.isEmbedding.homeomorphImage _).symm.trans <|
      (IsEmbedding.subtypeVal.homeomorphImage _).trans <|
      (Homeomorph.setCongr (Subtype.image_preimage_coe W B |>.trans
        (inter_eq_right.2 h.ball_subset))).trans <| e.trans <| Homeomorph.unitBall.symm.trans <|
      (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp)).toHomeomorph.trans Homeomorph.unitBall
  obtain ⟨j, hj, hji⟩ := exists_injOn_of_ballsNear hX hK b (fun N _ _ _ _ _ ι hι =>
    ballsNear_range hρ hρ0 hσ hσ0 hF hFi hΘ hΘi hΘF hB ι hι) hwu
  refine ⟨fun p => if hp : p ∈ W then j (w ⟨p, hp⟩) else 0, ?_, fun p hp q hq hpq => ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2
      ((hj.comp_continuous w.continuous mem_range_self).congr fun p => by simp)
  · simp only [dif_pos hp, dif_pos hq] at hpq
    exact Subtype.mk.inj (hwi (hji (mem_range_self _) (mem_range_self _) hpq))

end FurtherProofs.NearSpheres
