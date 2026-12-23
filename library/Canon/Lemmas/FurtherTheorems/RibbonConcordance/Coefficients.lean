/-
Homology over a ring when the integral homology of one complex is a summand of that of another.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.Incidence
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Direct summands of Khovanov homology under a change of coefficients

Let the integral Khovanov homology of a diagram be, in every height of one degree, a direct summand
of that of another diagram.  Then the same holds over every commutative ring.  The chains are free
of finite rank, so the inclusion and the projection of homology come from chain maps
(`FurtherTheorems.RibbonConcordance.exists_chainMap`).  Their composite differs from the identity by a
chain map that vanishes on homology, hence up to homotopy by one of square zero, and so the
projection can be corrected to a homotopy retraction
(`FurtherTheorems.RibbonConcordance.exists_homotopyRetraction`).  This one survives the change of
coefficients.

## Main results

* `FurtherTheorems.RibbonConcordance.exists_prod_linearEquiv_bracketHomology`: the homology of the
  bracket over a ring;
* `FurtherTheorems.RibbonConcordance.exists_prod_addEquiv_of_disjoint`: an injective map onto a
  direct summand, as an isomorphism with a product.
-/

namespace FurtherTheorems.RibbonConcordance

open KhovanovB Diagram

universe u

section Chains

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module.Free ℤ V]

/-- A map from a free module to the boundaries of `P` lifts to `P`. -/
theorem exists_lift_map {d : W →ₗ[ℤ] W} {P : Submodule ℤ W} (A : V →ₗ[ℤ] W)
    (hA : ∀ v, A v ∈ P.map d) : ∃ B : V →ₗ[ℤ] W, ∀ v, B v ∈ P ∧ d (B v) = A v := by
  obtain ⟨B, hB⟩ := Module.projective_lifting_property (d.submoduleMap P)
    (A.codRestrict (P.map d) hA) (d.submoduleMap_surjective P)
  exact ⟨P.subtype ∘ₗ B, fun v => ⟨(B v).2, congrArg Subtype.val (LinearMap.congr_fun hB v)⟩⟩

variable [Module.Finite ℤ V] {dV : V →ₗ[ℤ] V}

/-- The cycles in a direct summand of a free module of finite rank are a direct summand. -/
theorem exists_cycle_retraction (dV : V →ₗ[ℤ] V) {P : Submodule ℤ V}
    {π : V →ₗ[ℤ] V} (hπ : ∀ v, π v ∈ P) (hπP : ∀ v ∈ P, π v = v) :
    ∃ ρ : V →ₗ[ℤ] V, (∀ v, ρ v ∈ P ∧ dV (ρ v) = 0) ∧ ∀ v ∈ P, dV v = 0 → ρ v = v := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (dV ∘ₗ π).rangeRestrict LinearMap.id
    (dV ∘ₗ π).surjective_rangeRestrict
  have hσ' : ∀ v, dV (π (σ ((dV ∘ₗ π).rangeRestrict v))) = dV (π v) := fun v =>
    congrArg Subtype.val (LinearMap.congr_fun hσ ((dV ∘ₗ π).rangeRestrict v))
  refine ⟨π - π ∘ₗ σ ∘ₗ (dV ∘ₗ π).rangeRestrict, fun v => ⟨sub_mem (hπ _) (hπ _), ?_⟩,
    fun v hv h0 => ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    exact sub_eq_zero.2 (hσ' v).symm
  · have h1 : (dV ∘ₗ π).rangeRestrict v = 0 := Subtype.ext (by simp [hπP v hv, h0])
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, h1, map_zero, sub_zero, hπP v hv]

variable {dW : W →ₗ[ℤ] W} {P : ℤ → Submodule ℤ V} {Q : ℤ → Submodule ℤ W}

/-- **Chain maps from maps of cycles.**  A family of maps that carries the cycles of the pieces `P`
to cycles of the pieces `Q`, and boundaries to boundaries, extends to a chain map. -/
theorem exists_chainMap (hP : ∀ i, ∀ x ∈ P i, dV x ∈ P (i + 1))
    (hdV : ∀ i, ∀ x ∈ P i, dV (dV x) = 0)
    (hπ : ∀ i, ∃ π : V →ₗ[ℤ] V, (∀ v, π v ∈ P i) ∧ ∀ v ∈ P i, π v = v)
    (ζ : ℤ → V →ₗ[ℤ] W) (hζ : ∀ i, ∀ z ∈ P i, dV z = 0 → ζ i z ∈ Q i ∧ dW (ζ i z) = 0)
    (hζB : ∀ i, ∀ x ∈ P i, ζ (i + 1) (dV x) ∈ (Q i).map dW) :
    ∃ f : ℤ → V →ₗ[ℤ] W, (∀ i, ∀ x ∈ P i, f i x ∈ Q i ∧ dW (f i x) = f (i + 1) (dV x)) ∧
      ∀ i, ∀ z ∈ P i, dV z = 0 → f i z = ζ i z := by
  choose π hπ hπP using hπ
  choose ρ hρ hρZ using fun i => exists_cycle_retraction dV (hπ i) (hπP i)
  choose θ hθ using fun i => exists_lift_map (d := dW) (P := Q i) (ζ (i + 1) ∘ₗ dV ∘ₗ π i)
    fun v => hζB i _ (hπ i v)
  let f : ℤ → V →ₗ[ℤ] W := fun i => ζ i ∘ₗ ρ i + θ i ∘ₗ (LinearMap.id - ρ i)
  have hf : ∀ i x, f i x = ζ i (ρ i x) + θ i (x - ρ i x) := fun i x => rfl
  have hcyc : ∀ i, ∀ z ∈ P i, dV z = 0 → f i z = ζ i z := fun i z hz h0 => by
    rw [hf, hρZ i z hz h0, sub_self, map_zero, add_zero]
  refine ⟨f, fun i x hx => ⟨?_, ?_⟩, hcyc⟩
  · exact add_mem (hζ i _ (hρ i x).1 (hρ i x).2).1 (hθ i _).1
  · rw [hcyc (i + 1) _ (hP i x hx) (hdV i x hx), hf, map_add, (hζ i _ (hρ i x).1 (hρ i x).2).2,
      zero_add, (hθ i _).2, LinearMap.comp_apply, LinearMap.comp_apply,
      hπP i _ (sub_mem hx (hρ i x).1), map_sub dV, (hρ i x).2, sub_zero]

/-- **A split injection of homology comes from a homotopy retraction.**  Let `ζ` and `ξ` be maps of
cycles of two complexes of free modules of finite rank that respect boundaries, such that `ξ` after
`ζ` moves every cycle by a boundary.  Then there are chain maps `f` and `g` such that `g` after `f`
is homotopic to the identity. -/
theorem exists_homotopyRetraction [Module.Free ℤ W] [Module.Finite ℤ W]
    (hP : ∀ i, ∀ x ∈ P i, dV x ∈ P (i + 1)) (hQ : ∀ i, ∀ y ∈ Q i, dW y ∈ Q (i + 1))
    (hdV : ∀ i, ∀ x ∈ P i, dV (dV x) = 0) (hdW : ∀ i, ∀ y ∈ Q i, dW (dW y) = 0)
    (hπV : ∀ i, ∃ π : V →ₗ[ℤ] V, (∀ v, π v ∈ P i) ∧ ∀ v ∈ P i, π v = v)
    (hπW : ∀ i, ∃ π : W →ₗ[ℤ] W, (∀ v, π v ∈ Q i) ∧ ∀ v ∈ Q i, π v = v)
    (ζ : ℤ → V →ₗ[ℤ] W) (hζ : ∀ i, ∀ z ∈ P i, dV z = 0 → ζ i z ∈ Q i ∧ dW (ζ i z) = 0)
    (hζB : ∀ i, ∀ x ∈ P i, ζ (i + 1) (dV x) ∈ (Q i).map dW)
    (ξ : ℤ → W →ₗ[ℤ] V) (hξ : ∀ i, ∀ z ∈ Q i, dW z = 0 → ξ i z ∈ P i ∧ dV (ξ i z) = 0)
    (hξB : ∀ i, ∀ y ∈ Q i, ξ (i + 1) (dW y) ∈ (P i).map dV)
    (h : ∀ i, ∀ z ∈ P i, dV z = 0 → ξ i (ζ i z) - z ∈ (P (i - 1)).map dV) :
    ∃ (f : ℤ → V →ₗ[ℤ] W) (g : ℤ → W →ₗ[ℤ] V) (T : ℤ → V →ₗ[ℤ] V),
      (∀ i, ∀ x ∈ P i, f i x ∈ Q i ∧ dW (f i x) = f (i + 1) (dV x)) ∧
      (∀ i, ∀ y ∈ Q i, g i y ∈ P i ∧ dV (g i y) = g (i + 1) (dW y)) ∧
      ∀ i, ∀ x ∈ P i, T i x ∈ P (i - 1) ∧ g i (f i x) = x + dV (T i x) + T (i + 1) (dV x) := by
  obtain ⟨f, hf, hfZ⟩ := exists_chainMap hP hdV hπV ζ hζ hζB
  obtain ⟨g, hg, hgZ⟩ := exists_chainMap hQ hdW hπW ξ hξ hξB
  choose π hπ hπP using hπV
  choose ρ hρ hρZ using fun i => exists_cycle_retraction dV (hπ i) (hπP i)
  -- a homotopy on the cycles
  choose S hS using fun i => exists_lift_map (d := dV) (P := P (i - 1))
    ((g i ∘ₗ f i - LinearMap.id) ∘ₗ ρ i) fun v => by
      obtain ⟨h1, h2⟩ := hρ i v
      have h3 := hf i _ h1
      rw [h2, map_zero] at h3
      have h4 := h i _ h1 h2
      rw [← hfZ i _ h1 h2, ← hgZ i _ h3.1 h3.2] at h4
      exact h4
  have hSP : ∀ i v, S i v ∈ P (i - 1) := fun i v => (hS i v).1
  have hSP' : ∀ i v, S (i + 1) v ∈ P i := fun i v => by
    have := hSP (i + 1) v
    rwa [add_sub_cancel_right] at this
  have hSZ : ∀ i, ∀ z ∈ P i, dV z = 0 → dV (S i z) = g i (f i z) - z := fun i z hz h0 => by
    rw [(hS i z).2, LinearMap.comp_apply, hρZ i z hz h0]
    rfl
  have hP' : ∀ i, ∀ x ∈ P (i - 1), dV x ∈ P i := fun i x hx => by
    have := hP (i - 1) x hx
    rwa [sub_add_cancel] at this
  -- the remaining map vanishes on cycles
  let N : ℤ → V →ₗ[ℤ] V := fun i =>
    g i ∘ₗ f i - LinearMap.id - dV ∘ₗ S i - S (i + 1) ∘ₗ dV
  have hN : ∀ i x, N i x = g i (f i x) - x - dV (S i x) - S (i + 1) (dV x) := fun i x => rfl
  have hNZ : ∀ i, ∀ z ∈ P i, dV z = 0 → N i z = 0 := fun i z hz h0 => by
    rw [hN, hSZ i z hz h0, h0, map_zero, sub_self, sub_zero]
  have hNP : ∀ i, ∀ x ∈ P i, N i x ∈ P i ∧ dV (N i x) = 0 := fun i x hx => by
    refine ⟨sub_mem (sub_mem (sub_mem (hg i _ (hf i x hx).1).1 hx) (hP' i _ (hSP i x)))
      (hSP' i _), ?_⟩
    rw [hN, map_sub, map_sub, map_sub, hdV (i - 1) _ (hSP i x),
      hSZ (i + 1) _ (hP i x hx) (hdV i x hx), (hg i _ (hf i x hx).1).2, (hf i x hx).2]
    abel
  refine ⟨f, fun i => g i - N i ∘ₗ g i, fun i => S i - N (i - 1) ∘ₗ S i, hf, fun i y hy => ?_,
    fun i x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hg i y hy
    refine ⟨sub_mem h1 (hNP i _ h1).1, ?_⟩
    have h3 := (hg (i + 1) _ (hQ i y hy)).1
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, (hNP i _ h1).2, sub_zero, h2]
    rw [hNZ (i + 1) _ h3 (by rw [← h2]; exact hdV i _ h1), sub_zero]
  · refine ⟨sub_mem (hSP i x) (hNP (i - 1) _ (hSP i x)).1, ?_⟩
    have h1 : g i (f i x) = x + N i x + dV (S i x) + S (i + 1) (dV x) := by rw [hN]; abel
    have h2 : N i (dV (S i x)) = 0 := hNZ i _ (hP' i _ (hSP i x)) (hdV (i - 1) _ (hSP i x))
    have h3 : N i (N i x) = 0 := hNZ i _ (hNP i x hx).1 (hNP i x hx).2
    have h4 : N (i + 1 - 1) = N i := by rw [add_sub_cancel_right]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, h4, map_sub,
      (hNP (i - 1) _ (hSP i x)).2, sub_zero]
    rw [h1, map_add, map_add, map_add, h2, h3]
    abel

end Chains

section Split

variable {R : Type*} [Ring R] {V : Type*} {W : Type u} [AddCommGroup V] [AddCommGroup W]
  [Module R V] [Module R W]

/-- A submodule with a retraction is a direct summand. -/
theorem exists_prod_linearEquiv_of_leftInverse {F : V →ₗ[R] W} {G : W →ₗ[R] V}
    (h : ∀ v, G (F v) = v) : ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Nonempty ((V × M) ≃ₗ[R] W) := by
  refine ⟨↥(LinearMap.ker G), inferInstance, inferInstance,
    ⟨LinearEquiv.ofBijective (F.coprod (LinearMap.ker G).subtype) ⟨?_, fun w => ?_⟩⟩⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨v, m⟩ h0
    have h0' : F v + m = 0 := h0
    have hv : v = 0 := by
      have := congrArg G h0'
      rwa [map_add, h, LinearMap.mem_ker.1 m.2, add_zero, map_zero] at this
    subst hv
    rw [map_zero, zero_add] at h0'
    exact Prod.ext rfl (Subtype.ext h0')
  · refine ⟨(G w, ⟨w - F (G w), ?_⟩), ?_⟩
    · rw [LinearMap.mem_ker, map_sub, h, sub_self]
    · show F (G w) + (w - F (G w)) = w
      abel

/-- An injective map onto a direct summand of `q`, as an isomorphism of a product with `q`. -/
theorem exists_prod_addEquiv_of_disjoint {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) (hf : Function.Injective f) {p : Submodule R M}
    {q W : Submodule R N} (hd : Disjoint (p.map f) W) (hs : p.map f ⊔ W = q) :
    ∃ e : (p × W) ≃+ q, ∀ x : p × W, (e x : N) = f x.1 + x.2 := by
  have hW : W ≤ q := hs ▸ le_sup_right
  have hp : ∀ x ∈ p, f x ∈ q := fun x hx =>
    hs ▸ Submodule.mem_sup_left (Submodule.mem_map_of_mem hx)
  refine ⟨(LinearEquiv.ofBijective ((f.restrict hp).coprod (Submodule.inclusion hW))
    ⟨?_, ?_⟩).toAddEquiv, fun x => rfl⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x, w⟩ h
    have h' : f x + w = 0 := congrArg Subtype.val h
    have hfx : f x = -(w : N) := eq_neg_of_add_eq_zero_left h'
    have h0 : f x = 0 := (Submodule.disjoint_def.mp hd) _ (Submodule.mem_map_of_mem x.2)
      (hfx ▸ W.neg_mem w.2)
    have hx : (x : M) = 0 := hf (by rw [h0, map_zero])
    have hw : (w : N) = 0 := by simpa [h0] using h'
    ext <;> simp [hx, hw]
  · rintro ⟨y, hy⟩
    rw [← hs] at hy
    obtain ⟨_, ⟨x, hx, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    exact ⟨(⟨x, hx⟩, ⟨w, hw⟩), rfl⟩

end Split

section Quotients

variable {R : Type*} [Ring R] {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module R V]
  [Module R W]

/-- A map of cycles that respects boundaries induces a map of homology. -/
theorem exists_map_quotient {Z B : Submodule R V} {Z' B' : Submodule R W} (f : V →ₗ[R] W)
    (hf : ∀ z ∈ Z, f z ∈ Z') (hB : ∀ z ∈ B, f z ∈ B') :
    ∃ F : (↥Z ⧸ B.comap Z.subtype) →ₗ[R] ↥Z' ⧸ B'.comap Z'.subtype,
      ∀ z : ↥Z, F (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨f z, hf z z.2⟩ :=
  ⟨Submodule.mapQ _ _ (f.restrict hf) fun _ hz => hB _ hz, fun _ => rfl⟩

end Quotients

section Cast

variable (R : Type*) [CommRing R] {X Y : Type*} [Fintype X]

/-- A linear map between functions with integral values extends to functions with values in a
ring. -/
theorem exists_intCast_map (A : (X → ℤ) →ₗ[ℤ] (Y → ℤ)) :
    ∃ B : (X → R) →ₗ[R] (Y → R), ∀ x : X → ℤ, B (fun a => (x a : R)) = fun b => (A x b : R) := by
  classical
  refine ⟨Fintype.linearCombination R fun a b => (A (Pi.single a 1) b : R),
    fun x => funext fun b => ?_⟩
  have hx : A x b = ∑ a, x a * A (Pi.single a 1) b := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl
  rw [hx, Fintype.linearCombination_apply, Finset.sum_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun a _ => (Int.cast_mul _ _).symm

end Cast

section Pieces

variable (R : Type u) [CommRing R] {D : PD}

/-- The differential commutes with the change of coefficients. -/
theorem differential_intCast (f : EnhancedState D → ℤ) :
    differential R D (fun z => (f z : R)) = fun z => (differential ℤ D f z : R) := by
  funext z
  rw [differential_apply, differential_apply]
  push_cast
  rfl

/-- The chains of a bidegree are spanned by the integral ones. -/
theorem bracketPiece_le {i j : ℤ} {N : Submodule R (EnhancedState D → R)}
    (h : ∀ x ∈ bracketPiece ℤ D i j, (fun z => (x z : R)) ∈ N) : bracketPiece R D i j ≤ N := by
  classical
  intro f hf
  have hx : f = ∑ a, f a • (fun z => ((Pi.single a 1 : EnhancedState D → ℤ) z : R)) := by
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  refine sum_mem fun a _ => ?_
  by_cases ha : f a = 0
  · rw [ha, zero_smul]
    exact zero_mem _
  · refine N.smul_mem _ (h _ fun z hz => ?_)
    obtain rfl : z = a := by
      by_contra hza
      exact hz (Pi.single_eq_of_ne hza _)
    exact hf z ha

variable {D' : PD} {f f₁ : (EnhancedState D → ℤ) →ₗ[ℤ] (EnhancedState D' → ℤ)}
  {g g₁ : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R)}

/-- A map that carries the integral chains of a bidegree to chains of a bidegree does so with other
coefficients. -/
theorem mem_bracketPiece_of_intCast (hg : ∀ x, g (fun z => (x z : R)) = fun z => (f x z : R))
    {i j i' j' : ℤ} (h : ∀ x ∈ bracketPiece ℤ D i j, f x ∈ bracketPiece ℤ D' i' j') :
    ∀ x ∈ bracketPiece R D i j, g x ∈ bracketPiece R D' i' j' :=
  fun x hx => bracketPiece_le R (N := (bracketPiece R D' i' j').comap g) (fun x hx => by
    rw [Submodule.mem_comap, hg]
    exact fun z hz => h x hx z fun h0 => hz ((congrArg Int.cast h0).trans Int.cast_zero)) hx

/-- A map that commutes with the differentials on the integral chains of a bidegree does so with
other coefficients. -/
theorem differential_comm_of_intCast (hg : ∀ x, g (fun z => (x z : R)) = fun z => (f x z : R))
    (hg₁ : ∀ x, g₁ (fun z => (x z : R)) = fun z => (f₁ x z : R)) {i j : ℤ}
    (h : ∀ x ∈ bracketPiece ℤ D i j, differential ℤ D' (f x) = f₁ (differential ℤ D x)) :
    ∀ x ∈ bracketPiece R D i j, differential R D' (g x) = g₁ (differential R D x) :=
  fun x hx => bracketPiece_le R (N := LinearMap.eqLocus (differential R D' ∘ₗ g)
    (g₁ ∘ₗ differential R D)) (fun x hx => by
      rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply, hg,
        differential_intCast, h x hx, differential_intCast, hg₁]) hx

end Pieces

/-- A map of homology comes from a map of cycles, if the cycles are a direct summand of a free
module. -/
theorem exists_cycleMap {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module.Free ℤ V]
    {Z B : Submodule ℤ V} {Z' B' : Submodule ℤ W}
    (hZ : ∃ ρ : V →ₗ[ℤ] V, (∀ v, ρ v ∈ Z) ∧ ∀ z ∈ Z, ρ z = z)
    (φ : (↥Z ⧸ B.comap Z.subtype) →+ (↥Z' ⧸ B'.comap Z'.subtype)) :
    ∃ (ζ : V →ₗ[ℤ] W) (hζ : ∀ v, ζ v ∈ Z'), ∀ z : ↥Z,
      (Submodule.Quotient.mk ⟨ζ z, hζ z⟩ : ↥Z' ⧸ B'.comap Z'.subtype) =
        φ (Submodule.Quotient.mk z) := by
  obtain ⟨ρ, hρ, hρZ⟩ := hZ
  obtain ⟨ζ, hζ⟩ := Module.projective_lifting_property (B'.comap Z'.subtype).mkQ
    (φ.toIntLinearMap ∘ₗ (B.comap Z.subtype).mkQ ∘ₗ ρ.codRestrict Z hρ)
    (Submodule.mkQ_surjective _)
  refine ⟨Z'.subtype ∘ₗ ζ, fun v => (ζ v).2, fun z => ?_⟩
  refine (LinearMap.congr_fun hζ z).trans (congrArg φ (congrArg Submodule.Quotient.mk ?_))
  exact Subtype.ext (hρZ z z.2)

/-- **A split injection of homology comes from a homotopy retraction.**  Let the homology of a
complex of free modules of finite rank be a retract of that of another one, height by height.  Then
there are chain maps `f` and `g` such that `g` after `f` is homotopic to the identity.  The pieces
`P' i` and `Q' i` are those below `P i` and `Q i`. -/
theorem exists_homotopyRetraction_of_homology {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module.Free ℤ V] [Module.Free ℤ W] [Module.Finite ℤ V] [Module.Finite ℤ W]
    {dV : V →ₗ[ℤ] V} {dW : W →ₗ[ℤ] W} {P P' : ℤ → Submodule ℤ V} {Q Q' : ℤ → Submodule ℤ W}
    (hP' : ∀ i, P' i = P (i - 1)) (hQ' : ∀ i, Q' i = Q (i - 1))
    (hP : ∀ i, ∀ x ∈ P i, dV x ∈ P (i + 1)) (hQ : ∀ i, ∀ y ∈ Q i, dW y ∈ Q (i + 1))
    (hdV : ∀ i, ∀ x ∈ P i, dV (dV x) = 0) (hdW : ∀ i, ∀ y ∈ Q i, dW (dW y) = 0)
    (hπV : ∀ i, ∃ π : V →ₗ[ℤ] V, (∀ v, π v ∈ P i) ∧ ∀ v ∈ P i, π v = v)
    (hπW : ∀ i, ∃ π : W →ₗ[ℤ] W, (∀ v, π v ∈ Q i) ∧ ∀ v ∈ Q i, π v = v)
    (φ : ∀ i, (↥(LinearMap.ker dV ⊓ P i) ⧸
        ((P' i).map dV).comap (LinearMap.ker dV ⊓ P i).subtype) →+
      (↥(LinearMap.ker dW ⊓ Q i) ⧸ ((Q' i).map dW).comap (LinearMap.ker dW ⊓ Q i).subtype))
    (ψ : ∀ i, (↥(LinearMap.ker dW ⊓ Q i) ⧸
        ((Q' i).map dW).comap (LinearMap.ker dW ⊓ Q i).subtype) →+
      (↥(LinearMap.ker dV ⊓ P i) ⧸ ((P' i).map dV).comap (LinearMap.ker dV ⊓ P i).subtype))
    (h : ∀ i x, ψ i (φ i x) = x) :
    ∃ (f : ℤ → V →ₗ[ℤ] W) (g : ℤ → W →ₗ[ℤ] V) (T : ℤ → V →ₗ[ℤ] V),
      (∀ i, ∀ x ∈ P i, f i x ∈ Q i ∧ dW (f i x) = f (i + 1) (dV x)) ∧
      (∀ i, ∀ y ∈ Q i, g i y ∈ P i ∧ dV (g i y) = g (i + 1) (dW y)) ∧
      ∀ i, ∀ x ∈ P i, T i x ∈ P (i - 1) ∧ g i (f i x) = x + dV (T i x) + T (i + 1) (dV x) := by
  obtain rfl : P' = fun i => P (i - 1) := funext hP'
  obtain rfl : Q' = fun i => Q (i - 1) := funext hQ'
  choose ζ hζ hζφ using fun i => exists_cycleMap (by
    obtain ⟨π, hπ, hπP⟩ := hπV i
    obtain ⟨ρ, h1, h2⟩ := exists_cycle_retraction dV hπ hπP
    exact ⟨ρ, fun v => ⟨(h1 v).2, (h1 v).1⟩, fun z hz => h2 z hz.2 hz.1⟩) (φ i)
  choose ξ hξ hξψ using fun i => exists_cycleMap (by
    obtain ⟨π, hπ, hπP⟩ := hπW i
    obtain ⟨ρ, h1, h2⟩ := exists_cycle_retraction dW hπ hπP
    exact ⟨ρ, fun v => ⟨(h1 v).2, (h1 v).1⟩, fun z hz => h2 z hz.2 hz.1⟩) (ψ i)
  refine exists_homotopyRetraction hP hQ hdV hdW hπV hπW ζ (fun i z _ _ => (hζ i z).symm)
    (fun i x hx => ?_) ξ (fun i z _ _ => (hξ i z).symm) (fun i y hy => ?_) fun i z hz h0 => ?_
  · have h1 := hζφ (i + 1) ⟨dV x, hdV i x hx, hP i x hx⟩
    have h2 := (Submodule.Quotient.mk_eq_zero (((P (i + 1 - 1)).map dV).comap
      (LinearMap.ker dV ⊓ P (i + 1)).subtype) (x := ⟨dV x, hdV i x hx, hP i x hx⟩)).2
        ⟨x, by rwa [add_sub_cancel_right], rfl⟩
    rw [h2, map_zero, Submodule.Quotient.mk_eq_zero] at h1
    exact (congrArg (fun k => (Q k).map dW) (add_sub_cancel_right i 1)).le h1
  · have h1 := hξψ (i + 1) ⟨dW y, hdW i y hy, hQ i y hy⟩
    have h2 := (Submodule.Quotient.mk_eq_zero (((Q (i + 1 - 1)).map dW).comap
      (LinearMap.ker dW ⊓ Q (i + 1)).subtype) (x := ⟨dW y, hdW i y hy, hQ i y hy⟩)).2
        ⟨y, by rwa [add_sub_cancel_right], rfl⟩
    rw [h2, map_zero, Submodule.Quotient.mk_eq_zero] at h1
    exact (congrArg (fun k => (P k).map dV) (add_sub_cancel_right i 1)).le h1
  · have h1 := hξψ i ⟨ζ i z, hζ i z⟩
    rw [hζφ i ⟨z, h0, hz⟩, h, Submodule.Quotient.eq] at h1
    exact h1

/-- The chains of a bidegree are a direct summand. -/
theorem exists_bracketPiece_retraction (D : PD) (i j : ℤ) :
    ∃ π : (EnhancedState D → ℤ) →ₗ[ℤ] (EnhancedState D → ℤ),
      (∀ v, π v ∈ bracketPiece ℤ D i j) ∧ ∀ v ∈ bracketPiece ℤ D i j, π v = v := by
  classical
  refine ⟨LinearMap.pi fun x => if x.height = i ∧ x.qDegree = j then LinearMap.proj x else 0,
    fun v x hx => ?_, fun v hv => funext fun x => ?_⟩
  · by_contra h
    exact hx (by simp [LinearMap.pi_apply, h])
  · by_cases h : x.height = i ∧ x.qDegree = j
    · simp [LinearMap.pi_apply, h]
    · have h0 : v x = 0 := by
        by_contra h0
        exact h (hv x h0)
      simp [LinearMap.pi_apply, h, h0]

/-- **Universal coefficients for direct summands.**  If the integral homology of a diagram is a
direct summand of that of another diagram in every height of one degree, the homology over any
commutative ring is, too. -/
theorem exists_prod_linearEquiv_bracketHomology (R : Type u) [CommRing R] {D₀ D₁ : PD}
    {a₀ j₀ a₁ j₁ : ℤ} (h : ∀ i, ∃ (M : Type) (_ : AddCommGroup M),
      Nonempty ((bracketHomology ℤ D₀ (i + a₀) j₀ × M) ≃+ bracketHomology ℤ D₁ (i + a₁) j₁))
    (i : ℤ) : ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Nonempty ((bracketHomology R D₀ (i + a₀) j₀ × M) ≃ₗ[R] bracketHomology R D₁ (i + a₁) j₁) := by
  choose M hM e using h
  replace e := fun i => (e i).some
  let P : ℤ → Submodule ℤ (EnhancedState D₀ → ℤ) := fun i => bracketPiece ℤ D₀ (i + a₀) j₀
  let Q : ℤ → Submodule ℤ (EnhancedState D₁ → ℤ) := fun i => bracketPiece ℤ D₁ (i + a₁) j₁
  have hPB : ∀ i, bracketPiece ℤ D₀ (i + a₀ - 1) j₀ = P (i - 1) := fun i => by
    show _ = bracketPiece ℤ D₀ (i - 1 + a₀) j₀
    rw [add_sub_right_comm]
  have hQB : ∀ i, bracketPiece ℤ D₁ (i + a₁ - 1) j₁ = Q (i - 1) := fun i => by
    show _ = bracketPiece ℤ D₁ (i - 1 + a₁) j₁
    rw [add_sub_right_comm]
  have hP : ∀ i, ∀ x ∈ P i, differential ℤ D₀ x ∈ P (i + 1) := fun i x hx => by
    show _ ∈ bracketPiece ℤ D₀ (i + 1 + a₀) j₀
    rw [add_right_comm]
    exact differential_mem_bracketPiece ℤ D₀.isPlanar hx
  have hQ : ∀ i, ∀ x ∈ Q i, differential ℤ D₁ x ∈ Q (i + 1) := fun i x hx => by
    show _ ∈ bracketPiece ℤ D₁ (i + 1 + a₁) j₁
    rw [add_right_comm]
    exact differential_mem_bracketPiece ℤ D₁.isPlanar hx
  have hdd : ∀ (D : PD) (x : EnhancedState D → ℤ), differential ℤ D (differential ℤ D x) = 0 :=
    fun D x => LinearMap.congr_fun (differential_comp_differential ℤ D.isPlanar) x
  obtain ⟨f, g, T, hf, hg, hT⟩ := exists_homotopyRetraction_of_homology hPB hQB hP hQ
    (fun _ x _ => hdd D₀ x) (fun _ y _ => hdd D₁ y) (fun i => exists_bracketPiece_retraction D₀ _ _)
    (fun i => exists_bracketPiece_retraction D₁ _ _)
    (fun i => (e i).toAddMonoidHom.comp (AddMonoidHom.inl _ _))
    (fun i => (AddMonoidHom.fst _ _).comp (e i).symm.toAddMonoidHom)
    fun i x => congrArg Prod.fst ((e i).symm_apply_apply (x, 0))
  choose f' hf' using fun i => exists_intCast_map R (f i)
  choose g' hg' using fun i => exists_intCast_map R (g i)
  choose T' hT' using fun i => exists_intCast_map R (T i)
  have hfP := fun i => mem_bracketPiece_of_intCast R (hf' i) fun x hx => (hf i x hx).1
  have hfd := fun i => differential_comm_of_intCast R (hf' i) (hf' (i + 1))
    fun x hx => (hf i x hx).2
  have hgP := fun i => mem_bracketPiece_of_intCast R (hg' i) fun x hx => (hg i x hx).1
  have hgd := fun i => differential_comm_of_intCast R (hg' i) (hg' (i + 1))
    fun x hx => (hg i x hx).2
  have hTP := mem_bracketPiece_of_intCast R (hT' i) fun x hx => (hT i x hx).1
  have hgf : ∀ x ∈ bracketPiece R D₀ (i + a₀) j₀, g' i (f' i x) =
      x + differential R D₀ (T' i x) + T' (i + 1) (differential R D₀ x) := fun x hx => by
    have h1 := bracketPiece_le R (N := LinearMap.eqLocus (g' i ∘ₗ f' i) (LinearMap.id +
      differential R D₀ ∘ₗ T' i + T' (i + 1) ∘ₗ differential R D₀)) (fun x hx => by
        rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.add_apply,
          LinearMap.comp_apply, LinearMap.comp_apply, hf', hg', hT', differential_intCast,
          differential_intCast, hT', (hT i x hx).2]
        funext z
        push_cast [Pi.add_apply]
        rfl) hx
    rwa [LinearMap.mem_eqLocus, LinearMap.add_apply, LinearMap.add_apply] at h1
  have hi₀ : i + a₀ - 1 = i - 1 + a₀ := add_sub_right_comm _ _ _
  have hi₁ : i + a₁ - 1 = i - 1 + a₁ := add_sub_right_comm _ _ _
  obtain ⟨F, hF⟩ := exists_map_quotient
    (Z := LinearMap.ker (differential R D₀) ⊓ bracketPiece R D₀ (i + a₀) j₀)
    (B := (bracketPiece R D₀ (i + a₀ - 1) j₀).map (differential R D₀))
    (Z' := LinearMap.ker (differential R D₁) ⊓ bracketPiece R D₁ (i + a₁) j₁)
    (B' := (bracketPiece R D₁ (i + a₁ - 1) j₁).map (differential R D₁)) (f' i)
    (fun z hz => ⟨(hfd i z hz.2).trans (by rw [hz.1, map_zero]), hfP i z hz.2⟩) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hi₀] at hx
      rw [hi₁]
      refine ⟨f' (i - 1) x, hfP (i - 1) x hx, ?_⟩
      rw [hfd (i - 1) x hx, sub_add_cancel])
  obtain ⟨G, hG⟩ := exists_map_quotient
    (Z := LinearMap.ker (differential R D₁) ⊓ bracketPiece R D₁ (i + a₁) j₁)
    (B := (bracketPiece R D₁ (i + a₁ - 1) j₁).map (differential R D₁))
    (Z' := LinearMap.ker (differential R D₀) ⊓ bracketPiece R D₀ (i + a₀) j₀)
    (B' := (bracketPiece R D₀ (i + a₀ - 1) j₀).map (differential R D₀)) (g' i)
    (fun z hz => ⟨(hgd i z hz.2).trans (by rw [hz.1, map_zero]), hgP i z hz.2⟩) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hi₁] at hx
      rw [hi₀]
      refine ⟨g' (i - 1) x, hgP (i - 1) x hx, ?_⟩
      rw [hgd (i - 1) x hx, sub_add_cancel])
  have hGF : ∀ v, G (F v) = v := fun v => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [hF, hG, Submodule.Quotient.eq]
    refine ⟨T' i z, hi₀ ▸ hTP z z.2.2, ?_⟩
    have h2 := hgf z z.2.2
    rw [LinearMap.mem_ker.1 z.2.1, map_zero, add_zero] at h2
    show _ = g' i (f' i z) - (z : EnhancedState D₀ → R)
    rw [h2, add_sub_cancel_left]
  exact exists_prod_linearEquiv_of_leftInverse hGF

end FurtherTheorems.RibbonConcordance
