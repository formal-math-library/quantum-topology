/-
Invariant forms that kill orbit directions on a subset, read on orbifold sections.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.OrbifoldSection
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Forms on orbifold sections

A two-form on a manifold that is invariant under a group and pairs orbit directions to zero with
the tangent vectors of an invariant subset gives a two-form on each orbifold section of the
subset, by pullback. These forms are invariant under the symmetries of the sections and agree
under every map between sections that respects the orbits.

## Main definitions and statements

* `Manifold.KillsOrbits`: the form pairs orbit directions to zero with tangents of the subset.
* `Manifold.mfderiv_smul_eq_add`: the velocity of a moved family.
* `Manifold.pullback_smul_eq`: moving a family by a family of group elements changes no pullback.
* `Manifold.OrbifoldSection.pullback_rep`: invariance under the symmetries.
* `Manifold.OrbifoldSection.pullback_eq_of_lift`: all lifts of a section give one form.
* `Manifold.OrbifoldSection.apply_proj_orbit`: the parameter does not change along orbits.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] [ContMDiffSMul I J ∞ G M] {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {K : Subgroup G} {S : Set M}

variable (I J B) in
/-- The form pairs the directions of the orbits with the velocities of families of points of `S`,
parametrised by `B`, to zero. -/
def KillsOrbits (K : Subgroup G) (S : Set M)
    (σ : (y : M) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ (a : B → G) (p : B → M) (w : B) (y : M), MDifferentiableAt 𝓘(ℝ, B) I a w →
    MDifferentiableAt 𝓘(ℝ, B) J p w → (∀ᶠ z in 𝓝 w, a z ∈ K ∧ p z ∈ S) → a w = 1 → p w = y →
    ∀ u v : B, σ y ![mfderiv 𝓘(ℝ, B) J (fun z => a z • y) w u, mfderiv 𝓘(ℝ, B) J p w v] = 0

variable {σ : (y : M) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ}

omit [ChartedSpace H G] [LieGroup I ∞ G] [MulAction G M] [ContMDiffSMul I J ∞ G M] in
/-- Pullbacks at a point depend only on the map near the point. -/
theorem pullback_apply_congr {f f' : B → M} {w : B} (h : f =ᶠ[𝓝 w] f') :
    Manifold.pullback 𝓘(ℝ, B) J f σ w = Manifold.pullback 𝓘(ℝ, B) J f' σ w := by
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [Manifold.pullback_apply, Manifold.pullback_apply, h.mfderiv_eq]
  exact congrArg (fun y : M => (σ y : E' [⋀^Fin 2]→L[ℝ] ℝ) fun i =>
    (mfderiv 𝓘(ℝ, B) J f' w (u i) : E')) h.self_of_nhds

omit [LieGroup I ∞ G] in
/-- The velocity of a family moved by a family of group elements: an orbit direction at the
moved point and the velocity of the family moved by the value of the elements. -/
theorem mfderiv_smul_eq_add {h : B → G} {p : B → M} {w : B} (hh : MDifferentiableAt 𝓘(ℝ, B) I h w)
    (hp : MDifferentiableAt 𝓘(ℝ, B) J p w) (u : B) :
    (mfderiv 𝓘(ℝ, B) J (fun z => h z • p z) w u : E') =
      @id E' (mfderiv 𝓘(ℝ, B) J (fun z => (h z * (h w)⁻¹) • (h w • p w)) w u) +
        @id E' (mfderiv 𝓘(ℝ, B) J (fun z => h w • p z) w u) := by
  have hgd : MDifferentiableAt J J (fun z : M => h w • z) (p w) :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) (h w)).mdifferentiableAt (by simp)
  have hμ : MDifferentiableAt (I.prod J) J (fun q : G × M => q.1 • q.2) (h w, p w) :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := J) (n := ∞)).mdifferentiableAt (by simp)
  have h0 := mfderiv_comp_apply_of_eq (I'' := J) (g := fun q : G × M => q.1 • q.2)
    (f := fun z => (h z, p z)) w hμ (hh.prodMk hp) rfl u
  refine (h0.trans (mfderiv_prod_eq_add_apply hμ)).trans ?_
  rw [(hh.hasMFDerivAt.prodMk hp.hasMFDerivAt).mfderiv]
  have h1 := mfderiv_comp_apply_of_eq (I'' := J) (g := fun k : G => k • p w) (f := h) w
    ((contMDiff_id.smul (I := I) contMDiff_const).mdifferentiableAt (n := ∞) (by simp)) hh rfl u
  have h2 := mfderiv_comp_apply_of_eq (I'' := J) (g := fun z : M => h w • z) (f := p) w hgd hp
    rfl u
  have e1 : (fun k : G => k • p w) ∘ h = fun z => (h z * (h w)⁻¹) • (h w • p w) :=
    funext fun z => by simp [smul_smul]
  rw [e1] at h1
  exact (congrArg₂ (fun s t : E' => s + t) h1 h2).symm

/-- Moving a family of points of `S` by a smooth family in `K` does not change the pullback. -/
theorem pullback_smul_eq (hσ : KillsOrbits I J B K S σ)
    (hinv : ∀ k ∈ K, Manifold.pullback J J (fun z : M => k • z) σ = σ)
    (hS : ∀ k ∈ K, ∀ z ∈ S, k • z ∈ S) {h : B → G} {p : B → M} {w : B}
    (hh : MDifferentiableAt 𝓘(ℝ, B) I h w) (hp : MDifferentiableAt 𝓘(ℝ, B) J p w)
    (hev : ∀ᶠ z in 𝓝 w, h z ∈ K ∧ p z ∈ S) :
    Manifold.pullback 𝓘(ℝ, B) J (fun z => h z • p z) σ w =
      Manifold.pullback 𝓘(ℝ, B) J p σ w := by
  have hw := hev.self_of_nhds
  set g := h w with hg
  set y := g • p w with hy
  set a : B → G := fun z => h z * g⁻¹ with ha
  have had : MDifferentiableAt 𝓘(ℝ, B) I a w :=
    ((contMDiff_id.mul (contMDiff_const (c := g⁻¹))).mdifferentiableAt (n := ∞) (by simp)).comp w
      hh
  have hgd : MDifferentiableAt J J (fun z : M => g • z) (p w) :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiableAt (by simp)
  have hPd : MDifferentiableAt 𝓘(ℝ, B) J (fun z => g • p z) w := hgd.comp w hp
  have hFd : MDifferentiableAt 𝓘(ℝ, B) J (fun z => h z • p z) w :=
    ((ContMDiffSMul.contMDiff_smul (I := I) (I' := J) (n := ∞)).mdifferentiableAt
      (by simp)).comp w (hh.prodMk hp)
  have hK : ∀ᶠ z in 𝓝 w, a z ∈ K := hev.mono fun z hz => mul_mem hz.1 (inv_mem hw.1)
  have hzero : ∀ (P : B → M), MDifferentiableAt 𝓘(ℝ, B) J P w → (∀ᶠ z in 𝓝 w, P z ∈ S) →
      P w = y → ∀ u v, σ y ![mfderiv 𝓘(ℝ, B) J (fun z => a z • y) w u,
        mfderiv 𝓘(ℝ, B) J P w v] = 0 := fun P hP hPS hPy u v =>
    hσ a P w y had hP (hK.and hPS) (by simp [ha, hg]) hPy u v
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [Manifold.pullback_apply, Manifold.pullback_apply]
  conv_rhs => rw [← hinv g hw.1, Manifold.pullback_apply]
  have hP : ∀ v : B, (mfderiv J J (fun z : M => g • z) (p w) (mfderiv 𝓘(ℝ, B) J p w v) : E') =
      (mfderiv 𝓘(ℝ, B) J (fun z => g • p z) w v : E') := fun v =>
    (mfderiv_comp_apply_of_eq (I'' := J) (g := fun z : M => g • z) (f := p) w hgd hp rfl v).symm
  set s : E' [⋀^Fin 2]→L[ℝ] ℝ := σ y with hs
  set O : B → E' := fun v => (mfderiv 𝓘(ℝ, B) J (fun z => a z • y) w v : E') with hO
  set P : B → E' := fun v => (mfderiv 𝓘(ℝ, B) J (fun z => g • p z) w v : E') with hP'
  set F : B → E' := fun v => (mfderiv 𝓘(ℝ, B) J (fun z => h z • p z) w v : E') with hF
  have hOF : ∀ v v', s ![O v, F v'] = 0 := hzero _ hFd
    (hev.mono fun z hz => hS _ hz.1 _ hz.2) rfl
  have hOP : ∀ v v', s ![O v, P v'] = 0 := hzero _ hPd
    (hev.mono fun z hz => hS g hw.1 _ hz.2) rfl
  have key : ∀ b b' : B, s ![F b, F b'] = s ![P b, P b'] := fun b b' => by
    have hadd : ∀ x x' t : E', s ![x + x', t] = s ![x, t] + s ![x', t] := fun x x' t =>
      s.cons_add ![t] x x'
    have hneg : ∀ x t : E', s ![x, t] = -s ![t, x] := fun x t => by
      have h3 := s.toAlternatingMap.map_swap (i := (0 : Fin 2)) (j := 1) ![x, t] (by simp)
      rw [show (![x, t] ∘ Equiv.swap (0 : Fin 2) 1) = ![t, x] from
        funext fun i => by fin_cases i <;> simp] at h3
      exact neg_eq_iff_eq_neg.1 h3.symm
    rw [show F b = O b + P b from mfderiv_smul_eq_add hh hp _, hadd, hOF, zero_add, hneg,
      show F b' = O b' + P b' from mfderiv_smul_eq_add hh hp _, hadd, hOP, zero_add, ← hneg]
  have hvec : ∀ Q : B → E', (fun i => Q (u i)) = ![Q (u 0), Q (u 1)] := fun Q =>
    funext fun i => by fin_cases i <;> rfl
  calc s (fun i => F (u i)) = s ![F (u 0), F (u 1)] := by rw [hvec F]
    _ = s ![P (u 0), P (u 1)] := key (u 0) (u 1)
    _ = s (fun i => P (u i)) := by rw [hvec P]
    _ = _ := congrArg s (funext fun i => (hP (u i)).symm)

namespace OrbifoldSection

variable (hσ : KillsOrbits I J B K S σ)
  (hinv : ∀ k ∈ K, Manifold.pullback J J (fun z : M => k • z) σ = σ)
  (hS : ∀ k ∈ K, ∀ z ∈ S, k • z ∈ S)

include hinv hS hσ in
/-- The pullback of the form to a section is invariant under its symmetries. -/
theorem pullback_rep (c : OrbifoldSection I J B K S) (g : c.group) {w : B} (hw : w ∈ c.V) :
    Manifold.pullback 𝓘(ℝ, B) J (fun z => c.param (c.rep g z)) σ w =
      Manifold.pullback 𝓘(ℝ, B) J c.param σ w := by
  have he : (fun z => c.param (c.rep g z)) =ᶠ[𝓝 w] fun z => (g : G) • c.param z := by
    filter_upwards [c.isOpen_V.mem_nhds hw] with z hz
    exact (c.rep_mem g z hz).2.symm
  rw [← pullback_smul_eq hσ hinv hS (h := fun _ => (g : G)) mdifferentiableAt_const
    ((c.contMDiffOn_param.contMDiffAt (c.isOpen_V.mem_nhds hw)).mdifferentiableAt (by simp))
    (eventually_of_mem (c.isOpen_V.mem_nhds hw) fun z hz =>
      ⟨c.group_le g.2, (c.proj_param z hz).1.1⟩)]
  exact pullback_apply_congr he

include hinv hS hσ in
/-- A smooth family of points of `S` in the orbits of the points of a section has the pullback of
the section, when both pullbacks depend continuously on the parameter. -/
theorem pullback_eq_of_lift [IsTopologicalGroup G] [T1Space G] [FiniteDimensional ℝ B]
    (c : OrbifoldSection I J B K S) {O : Set B} (hO : IsOpen O) (hOV : O ⊆ c.V) {p : B → M}
    (hp : ContMDiffOn 𝓘(ℝ, B) J ∞ p O)
    (horb : ∀ w ∈ O, p w ∈ S ∧ ∃ k ∈ K, k • c.param w = p w)
    (hcp : ContinuousOn (X := B) (Y := B [⋀^Fin 2]→L[ℝ] ℝ)
      (Manifold.pullback 𝓘(ℝ, B) J p σ) O)
    (hcc : ContinuousOn (X := B) (Y := B [⋀^Fin 2]→L[ℝ] ℝ)
      (Manifold.pullback 𝓘(ℝ, B) J c.param σ) O)
    {w₀ : B} (hw₀ : w₀ ∈ O) :
    Manifold.pullback 𝓘(ℝ, B) J p σ w₀ = Manifold.pullback 𝓘(ℝ, B) J c.param σ w₀ := by
  have := c.finite_group
  obtain ⟨-, k, hk, hkw⟩ := horb w₀ hw₀
  have hz : ContMDiffOn 𝓘(ℝ, B) J ∞ (fun w => k⁻¹ • p w) O :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) k⁻¹).comp_contMDiffOn hp
  set N : Set B := O ∩ (fun w => k⁻¹ • p w) ⁻¹' c.U with hN
  have hNo : IsOpen N := hz.continuousOn.isOpen_inter_preimage hO c.isOpen_U
  have hwN : w₀ ∈ N := ⟨hw₀, by
    rw [mem_preimage, ← hkw, inv_smul_smul]
    exact (c.proj_param _ (hOV hw₀)).1.2⟩
  set t : B → B := fun w => c.proj (k⁻¹ • p w) with ht
  set l : B → G := fun w => k * c.shift (k⁻¹ • p w) with hl
  have hts : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ t N :=
    c.contMDiffOn_proj.comp (hz.mono inter_subset_left) fun w hw => hw.2
  have hls : ContMDiffOn 𝓘(ℝ, B) I ∞ l N :=
    contMDiffOn_const.mul (c.contMDiffOn_shift.comp (hz.mono inter_subset_left) fun w hw => hw.2)
  have hspec : ∀ w ∈ N, t w ∈ c.V ∧ l w ∈ K ∧ l w • c.param (t w) = p w := fun w hw => by
    obtain ⟨hV, hsK, hs⟩ :=
      c.shift_smul_param _ ⟨hS _ (inv_mem hk) _ (horb w hw.1).1, hw.2⟩
    exact ⟨hV, mul_mem hk hsK, by rw [hl, mul_smul, hs, smul_inv_smul]⟩
  have hpt : ∀ w ∈ N, Manifold.pullback 𝓘(ℝ, B) J p σ w =
      Manifold.pullback 𝓘(ℝ, B) J (c.param ∘ t) σ w := by
    intro w hw
    rw [← pullback_smul_eq hσ hinv hS ((hls.contMDiffAt (hNo.mem_nhds hw)).mdifferentiableAt
      (by simp)) (((c.contMDiffOn_param.contMDiffAt (c.isOpen_V.mem_nhds (hspec w hw).1)).comp w
        (hts.contMDiffAt (hNo.mem_nhds hw))).mdifferentiableAt (by simp))
      (eventually_of_mem (hNo.mem_nhds hw) fun z hz =>
        ⟨(hspec z hz).2.1, (c.proj_param _ (hspec z hz).1).1.1⟩)]
    exact pullback_apply_congr
      (eventually_of_mem (hNo.mem_nhds hw) fun z hz => (hspec z hz).2.2.symm)
  by_contra hne
  obtain ⟨W, hW, hWo, hwW⟩ := eventually_nhds_iff.1
    (((hcp.continuousAt (hO.mem_nhds hw₀)).ne_iff_eventually_ne
      (hcc.continuousAt (hO.mem_nhds hw₀))).1 hne |>.and (hNo.mem_nhds hwN))
  -- on `W` the parameter is everywhere moved by one of finitely many symmetries
  have hcl : ∀ g : c.group, IsClosed {w : W | c.rep g w = t w} := fun g =>
    isClosed_eq ((c.rep g).continuous.comp continuous_subtype_val)
      (hts.continuousOn.comp_continuous continuous_subtype_val fun w => (hW w w.2).2)
  have hcov : ⋃ g : c.group, {w : W | c.rep g w = t w} = univ := by
    refine eq_univ_of_forall fun w => mem_iUnion.2 ?_
    have hwN' := (hW w w.2).2
    obtain ⟨htV, hlK, hlw⟩ := hspec w hwN'
    obtain ⟨-, k', hk', hk'w⟩ := horb w hwN'.1
    obtain ⟨g, -, hg⟩ := c.eq_of_smul _ (hOV hwN'.1) _ htV ((l w)⁻¹ * k')
      (mul_mem (inv_mem hlK) hk') (by rw [mul_smul, hk'w, ← hlw, inv_smul_smul])
    exact ⟨g, hg⟩
  have : BaireSpace W := hWo.baireSpace
  have : Nonempty W := ⟨⟨w₀, hwW⟩⟩
  obtain ⟨g, ⟨w, hwW'⟩, hw⟩ := nonempty_interior_of_iUnion_of_closed hcl hcov
  have hnhds : (c.param ∘ t) =ᶠ[𝓝 w] fun z => c.param (c.rep g z) := by
    have h1 := (hWo.isOpenMap_subtype_val _ isOpen_interior).mem_nhds (mem_image_of_mem _ hw)
    exact eventually_of_mem h1 fun z ⟨z', hz', hzz⟩ => hzz ▸ congrArg c.param
      (interior_subset (s := {w : W | c.rep g w = t w}) hz').symm
  refine (hW w hwW').1 ?_
  rw [hpt w (hW w hwW').2, pullback_apply_congr hnhds,
    pullback_rep hσ hinv hS c g (hOV (hW w hwW').2.1)]

end OrbifoldSection

omit [ContMDiffSMul I J ∞ G M] [LieGroup I ∞ G] in
/-- The parameter of a section does not change along the orbit of one of its points. -/
theorem OrbifoldSection.apply_proj_orbit [ContinuousSMul G M] (c : OrbifoldSection I J B K S)
    (hS : ∀ k ∈ K, ∀ z ∈ S, k • z ∈ S) {v : B} (hv : v ∈ c.V) :
    ∀ᶠ k in 𝓝 (1 : G), k ∈ K → c.proj (k • c.param v) = v := by
  have := c.finite_group
  obtain ⟨⟨hvS, hvU⟩, hvp, -⟩ := c.proj_param v hv
  have hc : ContinuousAt (fun k : G => c.proj (k • c.param v)) 1 :=
    ContinuousAt.comp (g := c.proj) (by
      rw [one_smul]; exact c.contMDiffOn_proj.continuousOn.continuousAt (c.isOpen_U.mem_nhds hvU))
      (continuous_id.smul continuous_const).continuousAt
  have hfin : IsClosed (Set.range (fun g : c.group => c.rep g v) \ {v}) :=
    (Set.finite_range _).sdiff.isClosed
  filter_upwards [hc.preimage_mem_nhds (hfin.isOpen_compl.mem_nhds (by simp [hvp])),
    (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (c.isOpen_U.mem_nhds (show (1 : G) • c.param v ∈ c.U by rwa [one_smul]))] with k hk hkU hkK
  obtain ⟨hpV, hsK, hs⟩ := c.shift_smul_param _ ⟨hS k hkK _ hvS, hkU⟩
  obtain ⟨g, -, hg⟩ := c.eq_of_smul v hv _ hpV ((c.shift (k • c.param v))⁻¹ * k)
    (mul_mem (inv_mem hsK) hkK) (by rw [mul_smul, inv_smul_eq_iff]; exact hs.symm)
  by_contra hne
  exact hk ⟨⟨g, hg⟩, hne⟩

end Manifold
