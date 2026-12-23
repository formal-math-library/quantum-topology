/-
Exact triangles of homologies from chain maps and homotopies, and their eigenspaces.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.HomologyMap
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Summands

/-!
# Exact triangles

Three complexes `V → W → U → V` with chain maps whose composites are homotopic to zero, the
homotopies being `h₁`, `h₂` and `h₃`, give an exact triangle of homologies as soon as the maps
`f ∘ h₂ - h₃ ∘ g` and their rotations are bijective on homology.  Operators which the three maps
intertwine restrict the triangle to their generalised eigenspaces.

## Main results

* `FurtherProofs.AdmissibleFloer.range_eq_ker_of_triangle`: exactness.
* `FurtherProofs.AdmissibleFloer.map_maxGenEigenspace_eq`: exactness on generalised eigenspaces.
* `FurtherProofs.AdmissibleFloer.nonempty_equiv_of_exact`: if the third term has no such eigenvalue
  the eigenspaces of the other two are isomorphic.
-/

noncomputable section

open InstantonFloer.Admissible Module

namespace FurtherProofs.AdmissibleFloer

section Chains

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] {D : V →ₗ[ℂ] V} {E : W →ₗ[ℂ] W} {F : U →ₗ[ℂ] U}
  {f : V →ₗ[ℂ] W} {g : W →ₗ[ℂ] U} {k : U →ₗ[ℂ] V} {h₁ : V →ₗ[ℂ] U} {h₂ : W →ₗ[ℂ] V}
  {h₃ : U →ₗ[ℂ] W}

/-- **Exactness in the middle of a triangle.**  The map `f ∘ h₂ - h₃ ∘ g` has to be onto on the
homology of `W`, and its rotation `g ∘ h₃ - h₁ ∘ k` injective on that of `U`. -/
theorem range_eq_ker_of_triangle (hf : E ∘ₗ f = f ∘ₗ D) (hg : F ∘ₗ g = g ∘ₗ E)
    (hk : D ∘ₗ k = k ∘ₗ F) (e₁ : g ∘ₗ f = F ∘ₗ h₁ + h₁ ∘ₗ D) (e₂ : k ∘ₗ g = D ∘ₗ h₂ + h₂ ∘ₗ E)
    (e₃ : f ∘ₗ k = E ∘ₗ h₃ + h₃ ∘ₗ F)
    (hψ : ∀ y, E y = 0 → ∃ x z, E x = 0 ∧ y = f (h₂ x) - h₃ (g x) + E z)
    (hφ : ∀ x, F x = 0 → g (h₃ x) - h₁ (k x) ∈ LinearMap.range F → x ∈ LinearMap.range F) :
    LinearMap.range (homologyMap f hf) = LinearMap.ker (homologyMap g hg) := by
  have hg' (x : W) : F (g x) = g (E x) := LinearMap.congr_fun hg x
  have hk' (x : U) : D (k x) = k (F x) := LinearMap.congr_fun hk x
  have e₁' (x : V) : g (f x) = F (h₁ x) + h₁ (D x) := LinearMap.congr_fun e₁ x
  have e₂' (x : W) : k (g x) = D (h₂ x) + h₂ (E x) := LinearMap.congr_fun e₂ x
  have e₃' (x : U) : f (k x) = E (h₃ x) + h₃ (F x) := LinearMap.congr_fun e₃ x
  refine le_antisymm ?_ fun c hc => ?_
  · rintro _ ⟨c, rfl⟩
    obtain ⟨x, rfl⟩ := (boundariesIn D).mkQ_surjective c
    rw [LinearMap.mem_ker, homologyMap_mk, homologyMap_mk, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨h₁ x, ?_⟩
    have h := e₁' x
    rw [LinearMap.mem_ker.1 x.2, map_zero, add_zero] at h
    exact h.symm
  · obtain ⟨⟨y, hy⟩, rfl⟩ := (boundariesIn E).mkQ_surjective c
    rw [LinearMap.mem_ker, homologyMap_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
    obtain ⟨u, hu⟩ : ∃ u, F u = g y := hc
    obtain ⟨x, z, hx, rfl⟩ := hψ y hy
    obtain ⟨v, hv⟩ := hφ (g x) (by rw [hg', hx, map_zero]) <| by
      refine ⟨h₁ (h₂ x) - u + g z, ?_⟩
      have h1 := e₁' (h₂ x)
      have h2 := e₂' x
      rw [hx, map_zero, add_zero] at h2
      rw [map_add, map_sub, hu, hg', h2]
      simp only [map_add, map_sub, h1]
      abel
    have hd : D (h₂ x - k v) = 0 := by
      have h2 := e₂' x
      rw [hx, map_zero, add_zero] at h2
      rw [map_sub, hk', hv, h2, sub_self]
    refine ⟨(boundariesIn D).mkQ ⟨h₂ x - k v, hd⟩, ?_⟩
    rw [homologyMap_mk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨-(h₃ v + z), ?_⟩
    change E (-(h₃ v + z)) = f (h₂ x - k v) - (f (h₂ x) - h₃ (g x) + E z)
    rw [map_sub, e₃', hv, map_neg, map_add]
    abel

end Chains

section Eigenspaces

variable {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] {a : A →ₗ[ℂ] B} {b : B →ₗ[ℂ] C} {R : A →ₗ[ℂ] A} {S : B →ₗ[ℂ] B}
  {T : C →ₗ[ℂ] C}

/-- A map that intertwines two operators carries generalised eigenvectors to generalised
eigenvectors. -/
theorem apply_mem_maxGenEigenspace (ha : ∀ x, a (R x) = S (a x)) {z : ℂ} {x : A}
    (hx : x ∈ End.maxGenEigenspace R z) : a x ∈ End.maxGenEigenspace S z := by
  have h (k : ℕ) : ∀ x, ((S - z • (1 : End ℂ B)) ^ k) (a x) =
      a (((R - z • (1 : End ℂ A)) ^ k) x) := by
    induction k with
    | zero => exact fun x => rfl
    | succ k ih =>
      intro x
      have h1 : (S - z • (1 : End ℂ B)) (a x) = a ((R - z • (1 : End ℂ A)) x) := by simp [ha]
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, h1, ih]
  rw [End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by rw [h, hk, map_zero]⟩

/-- **An exact sequence is exact on generalised eigenspaces** of operators that it intertwines. -/
theorem map_maxGenEigenspace_eq [FiniteDimensional ℂ A] (ha : ∀ x, a (R x) = S (a x))
    (h : LinearMap.range a = LinearMap.ker b) (z : ℂ) :
    (End.maxGenEigenspace R z).map a = LinearMap.ker b ⊓ End.maxGenEigenspace S z := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨h ▸ ⟨x, rfl⟩, apply_mem_maxGenEigenspace ha hx⟩
  · obtain ⟨x, rfl⟩ : y ∈ LinearMap.range a := h ▸ hy.1
    have hx : x ∈ End.maxGenEigenspace R z ⊔ ⨆ (w : ℂ) (_ : w ≠ z), End.maxGenEigenspace R w := by
      rw [← iSup_split_single, End.iSup_maxGenEigenspace_eq_top]
      trivial
    obtain ⟨x₁, h₁, x₂, h₂, rfl⟩ := Submodule.mem_sup.1 hx
    have h₃ : a x₂ ∈ ⨆ (w : ℂ) (_ : w ≠ z), End.maxGenEigenspace S w := by
      have h₄ : (⨆ (w : ℂ) (_ : w ≠ z), End.maxGenEigenspace R w).map a ≤
          ⨆ (w : ℂ) (_ : w ≠ z), End.maxGenEigenspace S w := by
        simp only [Submodule.map_iSup]
        refine iSup₂_mono fun w _ => ?_
        rintro _ ⟨x, hx, rfl⟩
        exact apply_mem_maxGenEigenspace ha hx
      exact h₄ ⟨x₂, h₂, rfl⟩
    have h₅ : a x₂ ∈ End.maxGenEigenspace S z := by
      have := sub_mem hy.2 (apply_mem_maxGenEigenspace ha h₁)
      rwa [map_add, add_sub_cancel_left] at this
    have h₆ : a x₂ = 0 :=
      Submodule.disjoint_def.1 (End.independent_maxGenEigenspace S z) _ h₅ h₃
    exact ⟨x₁, h₁, by rw [map_add, h₆, add_zero]⟩

/-- **If the third term of an exact triangle has no such eigenvalue, the eigenspaces of the other two
are isomorphic.**  The triangle is `C → A → B → C` with the maps `c`, `a` and `b`. -/
theorem nonempty_equiv_of_exact [FiniteDimensional ℂ A] [FiniteDimensional ℂ C] {c : C →ₗ[ℂ] A}
    (ha : ∀ x, a (R x) = S (a x)) (hb : ∀ x, b (S x) = T (b x)) (hc : ∀ x, c (T x) = R (c x))
    (h : LinearMap.range a = LinearMap.ker b) (h' : LinearMap.range c = LinearMap.ker a) {z : ℂ}
    (hz : End.maxGenEigenspace T z = ⊥) :
    ∃ e : ↥(End.maxGenEigenspace R z) ≃ₗ[ℂ] ↥(End.maxGenEigenspace S z), ∀ x, (e x : B) = a x := by
  have h₁ := map_maxGenEigenspace_eq hc h' z
  rw [hz, Submodule.map_bot] at h₁
  have h₂ := map_maxGenEigenspace_eq ha h z
  have h₃ : End.maxGenEigenspace S z ≤ LinearMap.ker b := fun y hy => by
    have := apply_mem_maxGenEigenspace hb hy
    rwa [hz] at this
  rw [inf_eq_right.2 h₃] at h₂
  refine ⟨LinearEquiv.ofBijective
    (a.restrict fun x (hx : x ∈ End.maxGenEigenspace R z) => apply_mem_maxGenEigenspace ha hx)
    ⟨?_, ?_⟩, fun x => rfl⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    have h₄ : (x : A) ∈ LinearMap.ker a ⊓ End.maxGenEigenspace R z :=
      ⟨congrArg Subtype.val hx, x.2⟩
    rw [← h₁] at h₄
    exact h₄
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ : y ∈ (End.maxGenEigenspace R z).map a := h₂ ▸ hy
    exact ⟨⟨x, hx⟩, rfl⟩

end Eigenspaces

end FurtherProofs.AdmissibleFloer
