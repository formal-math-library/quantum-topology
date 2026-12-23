/-
Maps of cylinders are the identity on homology if they are onto.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Cylinders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Isomorphic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Metrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Numbers
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FiniteClasses

/-!
# Maps of cylinders

The composite of a cylinder with itself is diffeomorphic to the cylinder.  So on homology the map of
the cylinder is its own square, up to a sign.  If it is also onto, then it is the identity, up to
the same sign.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.IsCylinder.exists_agreeOnHomology`: the map of a cylinder.
-/

open Function
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A map of a complex which agrees on homology with a surjective one is onto on homology. -/
theorem AgreeOnHomology.exists_sub_mem_range {A : Type*} [AddCommGroup A] [IsNoetherian ℤ A]
    {d f g : Module.End ℤ A} (hfg : AgreeOnHomology d d f g) (hg : Surjective g) (hd : d ∘ₗ d = 0)
    (hf : ∀ a, d a = 0 → d (f a) = 0) {b : A} (hb : d b = 0) :
    ∃ a, d a = 0 ∧ b - f a ∈ LinearMap.range d := by
  have h1 {a : A} (ha : d a = 0) : d (g a) = 0 := by
    obtain ⟨c, hc⟩ := hfg a ha
    have h1 := LinearMap.congr_fun hd c
    rw [LinearMap.comp_apply, hc, map_sub, hf a ha, zero_sub, LinearMap.zero_apply] at h1
    exact neg_eq_zero.1 h1
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherian ℤ A›
    ⟨fun n => (LinearMap.ker d).comap (g ^ n), monotone_nat_of_le_succ fun n a ha => by
      rw [pow_succ']
      exact h1 ha⟩
  obtain ⟨c, rfl⟩ := Module.End.iterate_surjective hg (n + 1) b
  have h2 : c ∈ (LinearMap.ker d).comap (g ^ n) := (hn (n + 1) n.le_succ).ge hb
  refine ⟨(g ^ n) c, h2, ?_⟩
  rw [pow_succ', Module.End.mul_apply, ← neg_sub]
  exact neg_mem (hfg _ h2)

/-- **The map of a cylinder.**  Let the relation `IsMap` have the laws of `Numbers`, and let the
cylinder have a map onto the homology for each structure.  Then its maps are the identity. -/
theorem Bordism.IsCylinder.exists_agreeOnHomology {m : ℕ} {Y : Fin m → FramedSlice}
    {X Z : Bordism Y Y} {c i} (hX : X.IsCylinder c) (hi : X.IsDiffeomorphism Z i)
    {IsMap : ∀ {X : Bordism Y Y} {N : ∀ i, (Y i).FloerData}, X.Structure N N →
      Module.End ℤ (Chains N) → Prop}
    (hd : ∀ N : ∀ i, (Y i).FloerData, boundary N ∘ₗ boundary N = 0)
    (hcomm : ∃ ε : ℤˣ, ∀ {N} {S : X.Structure N N} {f}, IsMap S f →
      boundary N ∘ₗ f = ε • f ∘ₗ boundary N)
    (hhom : ∀ {X : Bordism Y Y} {N} {S : X.Structure N N} {f g}, IsMap S f → IsMap S g →
      AgreeOnHomology (boundary N) (boundary N) f g)
    (hdiff : ∃ ε : ℤˣ, ∀ {N} (S : X.Structure N N) (S' : Z.Structure N N),
      S.bundle.AgreesAlong S'.bundle i → ∃ f, IsMap S f ∧ IsMap S' (ε • f))
    (hcomp : ∃ ε : ℤˣ, ∀ {N} (S : X.Structure N N), ∃ f₁ f₂, IsMap S f₁ ∧ IsMap S f₂ ∧
      ∃ (k : ℕ) (S : Fin k → Z.Structure N N) (f : Fin k → Module.End ℤ (Chains N)),
        (∀ a, IsMap (S a) (f a)) ∧ (Pairwise fun a b => ¬(S a).IsEquiv (S b)) ∧
          ∑ a, f a = ε • f₂ ∘ₗ f₁)
    (hsurj : ∀ {N} (S : X.Structure N N), ∃ f g, IsMap S f ∧
      AgreeOnHomology (boundary N) (boundary N) f g ∧ Surjective g) :
    ∃ ε : ℤˣ, ∀ {N} {S : X.Structure N N} {f}, IsMap S f →
      AgreeOnHomology (boundary N) (boundary N) f (ε • LinearMap.id) := by
  obtain ⟨ε₀, h₀⟩ := hcomm
  obtain ⟨ε₁, h₁⟩ := hdiff
  obtain ⟨ε₂, h₂⟩ := hcomp
  refine ⟨ε₁ * ε₂, fun {N S f} hf b hb => ?_⟩
  have (i : Fin m) : Finite (N i).CriticalClass := (N i).isRegular.finite_criticalClass
  have hd0 {a} (ha : boundary N a = 0) : boundary N (f a) = 0 := by
    simpa [ha] using LinearMap.congr_fun (h₀ hf) a
  have hr {a} (ha : a ∈ LinearMap.range (boundary N)) : f a ∈ LinearMap.range (boundary N) := by
    obtain ⟨a, rfl⟩ := ha
    refine ⟨(ε₀ : ℤ) • f a, ?_⟩
    rw [map_smul, show boundary N (f a) = (ε₀ : ℤ) • f (boundary N a) from
      LinearMap.congr_fun (h₀ hf) a, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_smul]
  obtain ⟨g, g', hg, hgg', hg'⟩ := hsurj S
  have hs {b} (hb : boundary N b = 0) := ((hhom hf hg).trans hgg').exists_sub_mem_range hg' (hd N)
    (fun a => hd0) hb
  obtain ⟨f₁, f₂, hf₁, hf₂, k, S', f', hS', hne, hsum⟩ := h₂ S
  have h3 {a} (ha : boundary N a = 0) :
      f (f a) - ε₂ • ∑ i, f' i a ∈ LinearMap.range (boundary N) := by
    have h3 := (hhom hf hf₁).comp (hhom hf hf₂) (h₀ hf₁) (h₀ hf) a ha
    rwa [← LinearMap.sum_apply, hsum, LinearMap.smul_apply, smul_smul, Int.units_mul_self, one_smul]
  obtain ⟨F, hF, hF', -⟩ := hi.exists_structure N N
  have hk : Subsingleton (Fin k) := ⟨fun a b => by_contra fun hab =>
    hne hab ((hF' _ _).1 (hX.isEquiv _ _))⟩
  have h4 {a} (ha : boundary N a = 0) :
      f (f a) - (ε₁ * ε₂) • f a ∈ LinearMap.range (boundary N) := by
    rcases isEmpty_or_nonempty (Fin k) with hk' | ⟨⟨i⟩⟩
    · have h5 {a} (ha : boundary N a = 0) : f (f a) ∈ LinearMap.range (boundary N) := by
        simpa using h3 ha
      obtain ⟨c, hc, hac⟩ := hs ha
      have h6 := add_mem (h5 hc) (hr hac)
      rw [map_sub, add_sub_cancel] at h6
      exact sub_mem (h5 ha) (Submodule.smul_mem _ _ h6)
    · have h5 := h3 ha
      rw [Fintype.sum_subsingleton _ i] at h5
      obtain ⟨g, hg⟩ := hX.isEquiv S (F (S' i))
      obtain ⟨f₃, hf₃, hf₃'⟩ := h₁ S (S' i) (hg.trans_agreesAlong (hF _))
      have h6 := ((hhom (hS' i) hf₃').trans ((hhom hf₃ hf).smul ε₁)).smul ε₂ a ha
      simpa [mul_smul, Units.smul_def] using add_mem h5 h6
  generalize ε₁ * ε₂ = u at h4 ⊢
  obtain ⟨a, ha, hab⟩ := hs hb
  have h5 := add_mem (h4 ha) (sub_mem (hr hab) (Submodule.smul_mem _ (u : ℤ) hab))
  rw [map_sub, smul_sub] at h5
  convert h5 using 1
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Units.smul_def]
  abel

end FurtherProofs.MonopoleKnot
