/-
Systems of sites with a cocompact free symmetry group.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.OrderedTetrahedra
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.RepresentationTheory.Basic

/-!
# Cells of a symmetric system of sites

A group acts on a system of sites by automorphisms of the future cone, freely on the open cone,
and a compact set meets, up to scaling, the orbit of every point with at least two minimisers.
Then the cells with at least two sites and the tetrahedra fall into finitely many orbits, centres
can be chosen equivariantly.

## Main results

* `Hyperbolic.SiteCells.Sites.Action.nonempty_equivariant_centres`
* `Hyperbolic.SiteCells.Sites.Action.finite_orbits_tetrahedron`
-/

noncomputable section

open Filter Set
open scoped Topology Pointwise

namespace Hyperbolic.SiteCells.Sites

variable {ι G : Type*} [Group G] [MulAction G ι]

/-- An action of a group on a system of sites by automorphisms of the future cone, free on the
open cone, with a compact core for the points with several minimisers. -/
structure Action (S : Sites ι) (G : Type*) [Group G] [MulAction G ι] where
  /-- The linear automorphisms of the cone. -/
  rep : Representation ℝ G Space
  polar_rep : ∀ g x y, polar (rep g x) (rep g y) = polar x y
  rep_mem_future : ∀ g, ∀ x ∈ future, rep g x ∈ future
  rep_site : ∀ g a, rep g (S.site a) = S.site (g • a)
  free : ∀ g, ∀ x ∈ future, rep g x = x → g = 1
  /-- The compact set. -/
  core : Set Space
  isCompact_core : IsCompact core
  core_subset : core ⊆ future
  exists_mem_core : ∀ x ∈ future, 1 < (S.minimisers x).card →
    ∃ g, ∃ c : ℝ, 0 < c ∧ c • rep g x ∈ core

namespace Action

variable {S : Sites ι} (ρ : S.Action G)

/-- The determinant is invariant. -/
theorem quad_rep (g : G) (x : Space) : quad (ρ.rep g x) = quad x := by
  have h := ρ.polar_rep g x x
  rw [polar_self, polar_self] at h
  linarith

/-- The values transform with the sites. -/
theorem value_rep (g : G) (a : ι) (x : Space) :
    S.value (g • a) (ρ.rep g x) = S.value a x := by
  show polar (S.site (g • a)) (ρ.rep g x) = _
  rw [← ρ.rep_site, ρ.polar_rep]

variable [DecidableEq ι]

/-- The minimisers transform with the point. -/
theorem minimisers_rep (g : G) {x : Space} (hx : x ∈ future) :
    S.minimisers (ρ.rep g x) = g • S.minimisers x := by
  ext a
  rw [← Finset.inv_smul_mem_iff, S.mem_minimisers (ρ.rep_mem_future g x hx), S.mem_minimisers hx]
  constructor
  · intro h t
    rw [← ρ.value_rep g, ← ρ.value_rep g t, smul_inv_smul]
    exact h (g • t)
  · intro h t
    rw [← smul_inv_smul g a, ← smul_inv_smul g t, ρ.value_rep, ρ.value_rep]
    exact h (g⁻¹ • t)

include ρ in
/-- Translates of cells are cells. -/
theorem isCell_smul (g : G) {A : Finset ι} (h : S.IsCell A) : S.IsCell (g • A) := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨_, ρ.rep_mem_future g x hx, ρ.minimisers_rep g hx⟩

omit [DecidableEq ι] in
/-- The vectors of two sites sum to a point of the open cone. -/
theorem _root_.Hyperbolic.SiteCells.Sites.site_add_site_mem_future (S : Sites ι) {a b : ι}
    (hab : a ≠ b) : S.site a + S.site b ∈ future :=
  mem_future_of_quad_pos (add_mem_causal (S.site_mem a) (S.site_mem b)) (by
    have h := S.polar_lt hab
    rw [polar_self] at h
    rw [quad_add]
    linarith [(S.site_mem a).2.2, (S.site_mem b).2.2])

include ρ in
/-- Only the identity maps a set of several sites to itself. -/
theorem eq_one_of_smul_eq {A : Finset ι} (h : 1 < A.card) {g : G} (hg : g • A = A) : g = 1 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
  refine ρ.free g (∑ t ∈ A, S.site t) ?_ ?_
  · rw [← Finset.sum_sdiff (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)),
      add_comm, Finset.sum_pair hab]
    exact add_mem_future (S.site_add_site_mem_future hab) (Finset.sum_induction _ (· ∈ causal)
      (fun _ _ => add_mem_causal) ⟨le_rfl, le_rfl, by simp [quad]⟩ fun t _ => S.site_mem t)
  · rw [map_sum]
    simp only [ρ.rep_site]
    conv_rhs => rw [← hg, Finset.smul_finset_def, Finset.sum_image fun x _ y _ e =>
      MulAction.injective g e]

include ρ in
/-- **Finitely many cells with several sites up to symmetry**: all are translates of subsets of
one finite set of sites. -/
theorem exists_finset_forall_exists_smul_subset :
    ∃ F : Finset ι, ∀ A, S.IsCell A → 1 < A.card → ∃ g : G, g • A ⊆ F := by
  obtain ⟨q, hq⟩ := ρ.isCompact_core.exists_bound_of_continuousOn continuous_quad.continuousOn
  have hF := S.finite_le ρ.core ρ.isCompact_core ρ.core_subset (|S.bound| * √(|q|))
  refine ⟨hF.toFinset, fun A hA h1 => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hA
  obtain ⟨g, c, hc, hmem⟩ := ρ.exists_mem_core x hx h1
  refine ⟨g, fun a ha => hF.mem_toFinset.2 ⟨_, hmem, ?_⟩⟩
  rw [← ρ.minimisers_rep g hx, ← S.minimisers_smul hc (ρ.rep_mem_future g x hx),
    S.mem_minimisers (smul_mem_future hc (ρ.rep_mem_future g x hx))] at ha
  exact (IsMin.le_bound ha (ρ.core_subset hmem)).trans (mul_le_mul (le_abs_self _)
    (Real.sqrt_le_sqrt ((le_abs_self _).trans ((hq _ hmem).trans (le_abs_self q))))
    (Real.sqrt_nonneg _) (abs_nonneg _))

/-- A choice of centres commutes with the action. -/
def IsEquivariant (C : S.Centres) : Prop :=
  ∀ (g : G) A, S.IsCell A → C.centre (g • A) = ρ.rep g (C.centre A)

/-- **Equivariant centres exist.** -/
theorem nonempty_equivariant_centres : ∃ C : S.Centres, ρ.IsEquivariant C := by
  classical
  obtain ⟨C₀⟩ := S.nonempty_centres
  have hex : ∀ A : Finset ι, ∃ g : G,
      A = g • (Quotient.mk (MulAction.orbitRel G (Finset ι)) A).out := fun A => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact
      (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G (Finset ι)) A)).symm)
    exact ⟨g, hg.symm⟩
  choose γ hγ using hex
  let c : Finset ι → Space := fun A =>
    if h : ∃ a, A = {a} then S.site h.choose else ρ.rep (γ A) (C₀.centre ((γ A)⁻¹ • A))
  have hsingle : ∀ a, c {a} = S.site a := fun a => by
    have h : ∃ b, ({a} : Finset ι) = {b} := ⟨a, rfl⟩
    simp only [c, dif_pos h]
    exact congrArg S.site (Finset.singleton_inj.1 h.choose_spec).symm
  have hmulti : ∀ A : Finset ι, 1 < A.card →
      c A = ρ.rep (γ A) (C₀.centre ((γ A)⁻¹ • A)) := fun A h1 => by
    refine dif_neg ?_
    rintro ⟨a, rfl⟩
    simp at h1
  refine ⟨⟨c, hsingle, fun A hA h1 => ?_⟩, fun g A hA => ?_⟩
  · obtain ⟨h₁, h₂⟩ := C₀.centre_spec _ (ρ.isCell_smul (γ A)⁻¹ hA)
      (by rwa [Finset.card_smul_finset])
    rw [hmulti A h1]
    exact ⟨ρ.rep_mem_future _ _ h₁, by rw [ρ.minimisers_rep _ h₁, h₂, smul_inv_smul]⟩
  show c (g • A) = ρ.rep g (c A)
  rcases (Nat.one_le_iff_ne_zero.2 (Finset.card_pos.2 hA.nonempty).ne').eq_or_lt with h1 | h1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1.symm
    rw [Finset.smul_finset_singleton, hsingle, hsingle, ρ.rep_site]
  · have hout : (Quotient.mk (MulAction.orbitRel G (Finset ι)) (g • A)).out =
        (Quotient.mk (MulAction.orbitRel G (Finset ι)) A).out :=
      congrArg Quotient.out (Quotient.sound (MulAction.mem_orbit A g))
    have e₁ := hγ A
    have e₂ := hγ (g • A)
    rw [hout] at e₂
    set r := (Quotient.mk (MulAction.orbitRel G (Finset ι)) A).out with hr
    have hr1 : 1 < r.card := by rwa [e₁, Finset.card_smul_finset] at h1
    have hgγ : γ (g • A) = g * γ A := by
      rw [← inv_mul_eq_one]
      refine ρ.eq_one_of_smul_eq hr1 ?_
      rw [mul_smul, mul_smul, ← e₁, inv_smul_eq_iff]
      exact e₂
    rw [hmulti _ (by rwa [Finset.card_smul_finset]), hmulti A h1, hgγ, mul_inv_rev, mul_smul,
      inv_smul_smul, map_mul, Module.End.mul_apply]

/-- The action on flags. -/
def smulFlag (g : G) {k : ℕ} (f : S.Flag k) : S.Flag k where
  vertex i := g • f.vertex i
  strictMono_vertex _ _ hij := Finset.ssubset_iff_subset_ne.2
    ⟨Finset.smul_finset_subset_smul_finset_iff.2 (f.strictMono_vertex hij).subset,
      fun e => (f.strictMono_vertex hij).ne (MulAction.injective g e)⟩
  isCell_vertex i := ρ.isCell_smul g (f.isCell_vertex i)

/-- The vertices of a translate. -/
@[simp]
theorem smulFlag_vertex (g : G) {k : ℕ} (f : S.Flag k) (i : Fin (k + 1)) :
    (ρ.smulFlag g f).vertex i = g • f.vertex i := rfl

/-- The translate by the identity. -/
theorem one_smulFlag {k : ℕ} (f : S.Flag k) : ρ.smulFlag 1 f = f :=
  Flag.ext (funext fun _ => one_smul G _)

/-- The translate by a product. -/
theorem mul_smulFlag (g g' : G) {k : ℕ} (f : S.Flag k) :
    ρ.smulFlag (g * g') f = ρ.smulFlag g (ρ.smulFlag g' f) :=
  Flag.ext (funext fun _ => mul_smul g g' _)

include ρ in
/-- **Finitely many tetrahedra up to symmetry.** -/
theorem finite_orbits_tetrahedron :
    ∃ 𝒯 : Set S.Tetrahedron, 𝒯.Finite ∧ ∀ T, ∃ g : G, ρ.smulFlag g T ∈ 𝒯 := by
  obtain ⟨F, hF⟩ := ρ.exists_finset_forall_exists_smul_subset
  refine ⟨{T | ∀ i, T.vertex i ∈ F.powerset}, ?_, fun T => ?_⟩
  · refine Finite.of_finite_image (f := fun T => T.vertex) ((Set.Finite.pi
      fun _ : Fin 4 => F.powerset.finite_toSet).subset ?_) fun T _ T' _ e => Flag.ext e
    rintro v ⟨T, hT, rfl⟩
    exact fun i _ => hT i
  · obtain ⟨g, hg⟩ := hF _ (T.isCell_vertex 3) (T.one_lt_card_vertex (i := 3) (by decide))
    exact ⟨g, fun i => Finset.mem_powerset.2 ((Finset.smul_finset_subset_smul_finset_iff.2
      (T.strictMono_vertex.monotone (show i ≤ 3 from Fin.le_last i))).trans hg)⟩

end Action

end Hyperbolic.SiteCells.Sites
