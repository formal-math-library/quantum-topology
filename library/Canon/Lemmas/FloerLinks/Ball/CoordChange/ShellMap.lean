/-
Diffeomorphisms of the round shell of four-space and their smooth families.
-/
import Canon.Lemmas.FloerLinks.Ball.CollarCoordinates
import Canon.Lemmas.FloerLinks.BallCoordinates.ShellExtension

/-!
# Maps of the shell

A change of product coordinates is a diffeomorphism of the shell `1/2 ≤ ‖x‖ ≤ 1` of `ℝ⁴` that
preserves the orientation and each of the two spheres.  Two of them are joined when a chain of
smooth families of such maps leads from one to the other; no condition is put on the two spheres
beyond keeping each, and no product near them is asked.

## Main definitions and results

* `FloerLinks.Ball.IsShellMap D`, `FloerLinks.Ball.IsShellFamily F`: the maps, the families.
* `FloerLinks.Ball.ShellJoined D E`: the relation, an equivalence on maps of the shell.
* `FloerLinks.Ball.coneMap k`: the cone over a map of the sphere.
-/

open Set Function Metric
open scoped ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The map `D` is, near the shell, smooth with positive Jacobian, and it carries the shell onto
itself and each of the two spheres to itself. -/
structure IsShellMap (D : E₄ → E₄) : Prop where
  /-- It is smooth near the shell. -/
  exists_contDiffOn : ∃ W, IsOpen W ∧ roundShell ⊆ W ∧ ContDiffOn ℝ ∞ D W
  /-- It carries the shell one to one onto itself. -/
  bijOn : BijOn D roundShell roundShell
  /-- The outer sphere, and it alone, goes to the outer sphere. -/
  norm_eq_one_iff : ∀ x ∈ roundShell, ‖D x‖ = 1 ↔ ‖x‖ = 1
  /-- The inner sphere, and it alone, goes to the inner sphere. -/
  norm_eq_half_iff : ∀ x ∈ roundShell, ‖D x‖ = 1 / 2 ↔ ‖x‖ = 1 / 2
  /-- It keeps the orientation. -/
  det_pos : ∀ x ∈ roundShell, 0 < LinearMap.det (fderiv ℝ D x : E₄ →ₗ[ℝ] E₄)

/-- The maps `F u`, `0 ≤ u ≤ 1`, are maps of the shell, smooth jointly in the time and the point
near the times and points concerned. -/
structure IsShellFamily (F : ℝ → E₄ → E₄) : Prop where
  /-- It is smooth jointly. -/
  exists_contDiffOn :
    ∃ W, IsOpen W ∧ Icc (0 : ℝ) 1 ×ˢ roundShell ⊆ W ∧ ContDiffOn ℝ ∞ (uncurry F) W
  /-- Each stage is a map of the shell. -/
  isShellMap : ∀ u ∈ Icc (0 : ℝ) 1, IsShellMap (F u)

/-- A chain of families of maps of the shell leads from `D` to `E`; only values on the shell
count. -/
def ShellJoined : (E₄ → E₄) → (E₄ → E₄) → Prop :=
  Relation.ReflTransGen fun D E =>
    ∃ F, IsShellFamily F ∧ EqOn (F 0) D roundShell ∧ EqOn (F 1) E roundShell

/-- The cone over a map of the unit sphere. -/
def coneMap (k : sphere (0 : E₄) 1 → sphere (0 : E₄) 1) (x : E₄) : E₄ :=
  ‖x‖ • (k (LinkedBall.radialDir x) : E₄)

/-- The identity is a map of the shell. -/
theorem IsShellMap.refl : IsShellMap id :=
  ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_id⟩, bijOn_id _, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, fun x _ => by rw [fderiv_id, ContinuousLinearMap.coe_id, LinearMap.det_id]
                                      exact one_pos⟩

/-- A map of the shell followed by another is one. -/
theorem IsShellMap.comp {D E : E₄ → E₄} (hD : IsShellMap D) (hE : IsShellMap E) :
    IsShellMap (D ∘ E) := by
  obtain ⟨W, hW, hsW, hDW⟩ := hD.exists_contDiffOn
  obtain ⟨V, hV, hsV, hEV⟩ := hE.exists_contDiffOn
  have hmaps := hE.bijOn.mapsTo
  refine ⟨⟨V ∩ E ⁻¹' W, hEV.continuousOn.isOpen_inter_preimage hV hW,
      fun x hx => ⟨hsV hx, hsW (hmaps hx)⟩,
      hDW.comp (hEV.mono inter_subset_left) fun x hx => hx.2⟩,
    hD.bijOn.comp hE.bijOn, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (hD.norm_eq_one_iff _ (hmaps hx)).trans (hE.norm_eq_one_iff x hx)
  · exact (hD.norm_eq_half_iff _ (hmaps hx)).trans (hE.norm_eq_half_iff x hx)
  · rw [fderiv_comp x ((hDW.contDiffAt (hW.mem_nhds (hsW (hmaps hx)))).differentiableAt (by simp))
      ((hEV.contDiffAt (hV.mem_nhds (hsV hx))).differentiableAt (by simp))]
    exact (LinearMap.det_comp (fderiv ℝ D (E x) : E₄ →ₗ[ℝ] E₄)
      (fderiv ℝ E x : E₄ →ₗ[ℝ] E₄)).symm ▸ mul_pos (hD.det_pos _ (hmaps hx)) (hE.det_pos x hx)

/-- A map of the shell at every time is a family. -/
theorem IsShellMap.isShellFamily {D : E₄ → E₄} (hD : IsShellMap D) :
    IsShellFamily fun _ => D := by
  obtain ⟨W, hW, hsW, hDW⟩ := hD.exists_contDiffOn
  exact ⟨⟨univ ×ˢ W, isOpen_univ.prod hW, fun p hp => ⟨mem_univ _, hsW hp.2⟩,
    hDW.comp contDiffOn_snd fun p hp => hp.2⟩, fun _ _ => hD⟩

/-- Two families stage by stage make a family. -/
theorem IsShellFamily.comp {F G : ℝ → E₄ → E₄} (hF : IsShellFamily F) (hG : IsShellFamily G) :
    IsShellFamily fun u => F u ∘ G u := by
  obtain ⟨W, hW, hsW, hFW⟩ := hF.exists_contDiffOn
  obtain ⟨V, hV, hsV, hGV⟩ := hG.exists_contDiffOn
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => (p.1, G p.1 p.2)) V :=
    contDiffOn_fst.prodMk hGV
  exact ⟨⟨_, hc.continuousOn.isOpen_inter_preimage hV hW, fun p hp =>
      ⟨hsV hp, hsW ⟨hp.1, (hG.isShellMap p.1 hp.1).bijOn.mapsTo hp.2⟩⟩,
      hFW.comp (hc.mono inter_subset_left) fun p hp => hp.2⟩,
    fun u hu => (hF.isShellMap u hu).comp (hG.isShellMap u hu)⟩

/-- The times of a family run through any smooth change of time of the unit interval. -/
theorem IsShellFamily.reparam {F : ℝ → E₄ → E₄} (hF : IsShellFamily F) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hI : MapsTo a (Icc 0 1) (Icc 0 1)) :
    IsShellFamily fun u => F (a u) := by
  obtain ⟨W, hW, hsW, hFW⟩ := hF.exists_contDiffOn
  have hc : ContDiff ℝ ∞ fun p : ℝ × E₄ => (a p.1, p.2) :=
    (ha.comp contDiff_fst).prodMk contDiff_snd
  exact ⟨⟨(fun p : ℝ × E₄ => (a p.1, p.2)) ⁻¹' W, hW.preimage hc.continuous,
      fun p hp => hsW ⟨hI hp.1, hp.2⟩, hFW.comp hc.contDiffOn fun p hp => hp⟩,
    fun u hu => hF.isShellMap _ (hI hu)⟩

/-- The two ends of a family are joined. -/
theorem IsShellFamily.shellJoined {F : ℝ → E₄ → E₄} (hF : IsShellFamily F) {D E : E₄ → E₄}
    (h0 : EqOn (F 0) D roundShell) (h1 : EqOn (F 1) E roundShell) : ShellJoined D E :=
  Relation.ReflTransGen.single ⟨F, hF, h0, h1⟩

/-- Being joined is transitive. -/
theorem ShellJoined.trans {D E G : E₄ → E₄} (h : ShellJoined D E) (h' : ShellJoined E G) :
    ShellJoined D G :=
  Relation.ReflTransGen.trans h h'

/-- Joined maps stay joined after one map of the shell is put before both. -/
theorem ShellJoined.comp_right {D E H : E₄ → E₄} (h : ShellJoined D E) (hH : IsShellMap H) :
    ShellJoined (D ∘ H) (E ∘ H) :=
  Relation.ReflTransGen.lift (· ∘ H) (fun _ _ ⟨F, hF, h0, h1⟩ =>
    ⟨fun u => F u ∘ H, hF.comp hH.isShellFamily, fun _ hx => h0 (hH.bijOn.mapsTo hx),
      fun _ hx => h1 (hH.bijOn.mapsTo hx)⟩) _ _ h

end FloerLinks.Ball

end
