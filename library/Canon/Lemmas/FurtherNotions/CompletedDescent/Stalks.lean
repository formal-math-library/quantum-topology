/-
Descent in differentiable cochain complexes is descent on the stalks.
-/
import Canon.Lemmas.FurtherNotions.CompletedDescent.DifferentiableValues
import Canon.Lemmas.FurtherNotions.CompletedDescent.SmoothFamilies
import Canon.Lemmas.FurtherNotions.CompletedDescent.SmoothStalks

/-!
# Descent on the stalks

Costello and Gwilliam's differentiable vector spaces are sheaves on the manifolds, and the
quasi-isomorphisms of their complexes are those of complexes of sheaves: the maps that are
quasi-isomorphisms on the stalks, the germs at zero of the maps from the Euclidean spaces.  So
descent in differentiable cochain complexes can be tested there.

## Main result

* `FurtherNotions.PrefactorizationAlgebra.satisfiesDifferentiableWeissDescent_iff_stalk`.
-/

open Set Filter TopologicalSpace SmoothStalks
open scoped Manifold ContDiff Topology

universe u v w

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type u} [CommRing R] [Algebra ℝ R] {X : Type w} [TopologicalSpace X]
  {F : PrefactorizationAlgebra.{v} R X} {S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p)}
  {probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)}

/-- **Descent in differentiable cochain complexes is descent on the stalks**: for every Weiss cover
the map of the completed Čech complex to the complex of the whole is, on each step of the
filtration, a quasi-isomorphism on the germs at zero of the smooth maps from each Euclidean
space. -/
theorem satisfiesDifferentiableWeissDescent_iff_stalk :
    SatisfiesDifferentiableWeissDescent F S probe ↔
      (HasDifferentiableValues F probe ∧ IsDifferentiableFiltration F S probe) ∧
        ∀ (U : Opens X) (ι : Type w) (V : ι → Opens X) (hV : U.IsWeissCover V) (k d : ℕ),
          IsQuasiIsoOn
            (fun m => stalk (fun d N _ _ => {c : N → CechFamily F V |
              IsSmoothCechFamily F S probe V d m c ∧ ∀ t p i q, c t p i q ∈ S k _ q}) d)
            (fun m => Germ.map (cechDifferential F S V m))
            (fun m => stalk (fun d N _ _ => {b : N → ∀ q, (F.obj U).X q |
              (∀ t q, q ≠ m → b t q = 0) ∧
              (∀ q, ∀ φ ∈ probe U q, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => φ (b t q)) ∧
                ∀ t q, b t q ∈ S k U q}) d)
            (fun _ => Germ.map fun b q => (F.obj U).d (q - 1) q (b (q - 1)))
            (Germ.map (cechAugmentation F S V hV.1)) := by
  refine and_congr_right fun ⟨hP, hS, _⟩ => ?_
  let (U : Opens X) (p : ℤ) : Module ℝ ((F.obj U).X p) :=
    Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
  have (U : Opens X) (p : ℤ) : IsScalarTower ℝ R ((F.obj U).X p) :=
    .of_algebraMap_smul fun _ _ => rfl
  have hadd {U : Opens X} {p : ℤ} {φ : (F.obj U).X p → ℝ} (hφ : φ ∈ probe U p) (x y) :
      φ (x + y) = φ x + φ y := (hP.1 U p).map_add ⟨φ, hφ⟩ x trivial y trivial
  have hSadd (k : ℕ) (U : Opens X) (p : ℤ) (r : ℝ) {a b : (F.obj U).X p} (ha : a ∈ S k U p)
      (hb : b ∈ S k U p) : r • a + b ∈ S k U p := by
    obtain ⟨N, hN⟩ := hS.exists_submodule k U p
    have h1 := hS.smul_mem r ha
    rw [← hN] at hb h1 ⊢
    exact N.add_mem h1 hb
  have hr (U : Opens X) (r : ℝ) (b : ∀ q, (F.obj U).X q) : r • b = algebraMap ℝ R r • b :=
    funext fun q => (algebraMap_smul R r (b q)).symm
  have key (U : Opens X) (ι : Type w) (V : ι → Opens X) (hV : U.IsWeissCover V) (k : ℕ) := by
    have hr' (r : ℝ) (c : CechFamily F V) : r • c = algebraMap ℝ R r • c :=
      funext fun p => funext fun i => funext fun q => (algebraMap_smul R r (c p i q)).symm
    have h0 (m : ℤ) : IsCompletedCechCochain F S V m 0 :=
      ⟨fun _ _ _ _ => rfl, fun j => finite_empty.subset fun σ hσ => hσ (hS.zero_mem j _ _)⟩
    let L (m : ℤ) : Submodule ℝ (CechFamily F V) :=
      { carrier := {c | IsCompletedCechCochain F S V m c}
        add_mem' := fun {a b} ha hb => by
          simpa using isCompletedCechCochain_smul_add hS ha hb 1
        zero_mem' := h0 m
        smul_mem' := fun r a ha => by
          rw [hr']
          simpa using isCompletedCechCochain_smul_add hS ha (h0 m) (algebraMap ℝ R r) }
    refine isQuasiIsoOn_iff_stalk (S := L) (S' := fun _ => ⊤)
      (C := fun m d N _ _ => {c : N → CechFamily F V |
        IsSmoothCechFamily F S probe V d m c ∧ ∀ t p i q, c t p i q ∈ S k _ q})
      (D := fun m d N _ _ => {b : N → ∀ q, (F.obj U).X q | (∀ t q, q ≠ m → b t q = 0) ∧
        (∀ q, ∀ φ ∈ probe U q, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => φ (b t q)) ∧
          ∀ t q, b t q ∈ S k U q})
      (dC := cechDifferential F S V) (dD := fun _ b q => (F.obj U).d (q - 1) q (b (q - 1)))
      (f := cechAugmentation F S V hV.1) (fun m => ⟨fun hc t => ?_, fun hc ψ hψ => ?_, fun h => ?_,
        ?_, fun hc hc' χ hχ => ?_⟩)
      (fun m => ⟨fun _ _ => trivial, fun hb ψ hψ => ?_, fun h => ?_, ?_, fun hb hb' χ hχ => ?_⟩)
      (fun m r a ha b hb => ?_) (fun m r a _ b _ => ?_) (fun m r a ha b hb => ?_)
    · refine ⟨hc.1.1 t, fun j => ?_⟩
      obtain ⟨W, hW, hfin⟩ := hc.1.2.1 j t
      exact hfin.subset fun σ hσ => ⟨t, mem_of_mem_nhds hW, hσ⟩
    · refine ⟨⟨fun t => hc.1.1 (ψ t), fun j t₀ => ?_, fun p i q φ hφ =>
        (hc.1.2.2 p i q φ hφ).comp hψ⟩, fun t => hc.2 (ψ t)⟩
      obtain ⟨W, hW, hfin⟩ := hc.1.2.1 j (ψ t₀)
      exact ⟨ψ ⁻¹' W, hψ.continuous.continuousAt hW, hfin.subset fun σ ⟨t, ht, h⟩ => ⟨ψ t, ht, h⟩⟩
    · choose c' hc' h using h
      have hc (t) := (h t).self_of_nhds
      refine ⟨⟨fun t p i q hq => hc t ▸ (hc' t).1.1 t p i q hq, fun j t₀ => ?_, fun p i q φ hφ t₀ =>
        ((hc' t₀).1.2.2 p i q φ hφ t₀).congr_of_eventuallyEq ((h t₀).mono fun t ht =>
          congrArg (fun c : CechFamily F V => φ (c p i q)) ht)⟩, fun t => hc t ▸ (hc' t).2 t⟩
      obtain ⟨W, hW, hfin⟩ := (hc' t₀).1.2.1 j t₀
      exact ⟨_, inter_mem hW (h t₀), hfin.subset fun σ ⟨t, ht, h⟩ => ⟨t, ht.1, ht.2 ▸ h⟩⟩
    · exact ⟨⟨fun _ _ _ _ _ => rfl, fun j t₀ => ⟨univ, univ_mem, finite_empty.subset
        fun σ ⟨_, _, h⟩ => h (hS.zero_mem j _ _)⟩, fun _ _ _ _ _ => contMDiff_const⟩,
        fun _ _ _ _ => hS.zero_mem _ _ _⟩
    · refine ⟨⟨fun t p i q hq => ?_, fun j t₀ => ?_, fun p i q φ hφ => ?_⟩, fun t p i q =>
        hSadd _ _ _ _ (hc.2 t p i q) (hc'.2 t p i q)⟩
      · exact (congrArg₂ (χ t • · + ·) (hc.1.1 t p i q hq) (hc'.1.1 t p i q hq)).trans
          ((add_zero _).trans (smul_zero _))
      · obtain ⟨W, hW, hfin⟩ := hc.1.2.1 j t₀
        obtain ⟨W', hW', hfin'⟩ := hc'.1.2.1 j t₀
        refine ⟨_, inter_mem hW hW', (hfin.union hfin').subset fun σ ⟨t, ht, h⟩ => ?_⟩
        by_contra h'
        rw [mem_union, not_or] at h'
        exact h (hSadd _ _ _ _ (not_not.1 fun h => h'.1 ⟨t, ht.1, h⟩)
          (not_not.1 fun h => h'.2 ⟨t, ht.2, h⟩))
      · refine ((hχ.mul (hc.1.2.2 p i q φ hφ)).add (hc'.1.2.2 p i q φ hφ)).congr fun t => ?_
        exact (hadd hφ _ _).trans (congrArg (· + _) (hP.map_smul hφ _ _))
    · exact ⟨fun t => hb.1 (ψ t), fun q φ hφ => (hb.2.1 q φ hφ).comp hψ, fun t => hb.2.2 (ψ t)⟩
    · choose b' hb' h using h
      have hb (t) := (h t).self_of_nhds
      exact ⟨fun t => hb t ▸ (hb' t).1 t, fun q φ hφ t₀ =>
        ((hb' t₀).2.1 q φ hφ t₀).congr_of_eventuallyEq ((h t₀).mono fun t ht =>
          congrArg (fun b : ∀ q, (F.obj U).X q => φ (b q)) ht), fun t => hb t ▸ (hb' t).2.2 t⟩
    · exact ⟨fun _ _ _ => rfl, fun _ _ _ => contMDiff_const, fun _ _ => hS.zero_mem _ _ _⟩
    · refine ⟨fun t q hq => ?_, fun q φ hφ => ?_, fun t q =>
        hSadd _ _ _ _ (hb.2.2 t q) (hb'.2.2 t q)⟩
      · exact (congrArg₂ (χ t • · + ·) (hb.1 t q hq) (hb'.1 t q hq)).trans
          ((add_zero _).trans (smul_zero _))
      · refine ((hχ.mul (hb.2.1 q φ hφ)).add (hb'.2.1 q φ hφ)).congr fun t => ?_
        exact (hadd hφ _ _).trans (congrArg (· + _) (hP.map_smul hφ _ _))
    · rw [hr', hr']
      exact cechDifferential_smul_add hS ha hb _
    · rw [hr, hr]
      exact funext fun q => by simp
    · rw [hr, hr']
      exact cechAugmentation_smul_add hS hV.1 ha hb _
  exact ⟨fun h' U ι V hV k => (key U ι V hV k).1 fun d N _ _ _ _ _ => h' d N U ι V hV k,
    fun h' d N _ _ _ _ _ U ι V hV k => (key U ι V hV k).2 (h' U ι V hV k) d N⟩

end FurtherNotions.PrefactorizationAlgebra
