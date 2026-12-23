import Canon.Lemmas.InfinityCat.Straightening.BoundaryValues
import Canon.Lemmas.InfinityCat.Straightening.Systems
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# CoCartesian systems with prescribed boundary transports

On a coCartesian family over `S × Δ[n + 1]`, transports on the proper chains in its part over the
boundary that follow a simplex `z` of the nerve of coCartesian fibrations, and an extension of
their boundary transport to all chains out of `0`, give a coCartesian system with simplex `z`.

## Main results

* `InfinityCat.Straightening.exists_system_of_boundary`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityFoundations
open CoherentNerve (Chains)

namespace InfinityCat.Straightening

open LeftStraighten

variable {S : SSet.{u}} {n : ℕ}

/-- The inclusion of the product with the boundary into the product with the simplex. -/
noncomputable abbrev boundaryIncl (S : SSet.{u}) (n : ℕ) :
    S ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ S ⊗ Δ[n + 1] :=
  S ◁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι

/-- The inclusion of the product with the boundary is injective on simplices. -/
theorem mono_boundaryIncl (S : SSet.{u}) (n : ℕ) : Mono (boundaryIncl S n) := by
  have : ∀ d, Mono ((boundaryIncl S n).app d) := fun d => (mono_iff_injective _).2
    fun a b h => Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg Prod.snd h :))
  exact NatTrans.mono_of_mono_app _

/-- The boundary contains all vertices. -/
theorem exists_boundaryIncl_eq_const (i : Fin (n + 2)) (d : SimplexCategoryᵒᵖ) (s : S.obj d) :
    ∃ b, (boundaryIncl S n).app d b = (s, stdSimplex.const (n + 1) i d) := by
  refine ⟨(s, ⟨stdSimplex.const (n + 1) i d, fun h => ?_⟩), rfl⟩
  obtain ⟨v, hv⟩ := exists_ne i
  obtain ⟨_, hl⟩ := h v
  exact hv hl.symm

variable {e : Family (S ⊗ Δ[n + 1])} {z : (coCartesianFibrationCategory S).obj (op ⦋n + 1⦌)}
  (p : PartialSystem (boundaryIncl S n) (e.pull (boundaryIncl S n))
    fun i => (overDiagram z).obj ⟨⟨i⟩⟩)

/-- **A coCartesian system from an extension of the boundary transport.** -/
theorem exists_system_of_boundary (he : IsCoCartesianFamily e) (hp : p.AgreesAlong)
    (hpres : ∀ (i : Fin (n + 2)) (x : ((overDiagram z).obj ⟨⟨i⟩⟩).left _⦋1⦌)
      (I : (out.{u} i).obj (op ⦋1⦌)) (hI : I ∈ (out.proper i).obj (op ⦋1⦌)),
      IsCoCartesianEdge ((overDiagram z).obj ⟨⟨i⟩⟩).hom x →
        IsCoCartesianEdge (e.pull (boundaryIncl S n)).proj (p.app i x I hI))
    (ζ : ((overDiagram z).obj ⟨⟨0⟩⟩).left ⊗ out.{u} (0 : Fin (n + 2)) ⟶ e.total)
    (hζ : ζ ≫ e.proj = ((overDiagram z).obj ⟨⟨0⟩⟩).hom ⊗ₘ out.maxMap 0)
    (hζc : PreservesCoCartesian ((overDiagram z).obj ⟨⟨0⟩⟩).hom e.proj ζ)
    (hζb : _ ◁ (out.boundaryChains n).ι ≫ ζ = p.boundaryMapAlong hp ≫ e.pullMap _) :
    ∃ (σ : System e fun i => (overDiagram z).obj ⟨⟨i⟩⟩)
      (hq : IsCoCartesianSimplex ⦋n + 1⦌ ⟨e, _, σ⟩), toNerve hq = z ∧
      ∀ (i : Fin (n + 2)) (d : SimplexCategoryᵒᵖ) (x : ((overDiagram z).obj ⟨⟨i⟩⟩).left.obj d)
        (I : (out.{u} i).obj d) (hI : I ∈ (out.proper i).obj d),
        (σ.map i).app d (x, I) = (e.pullMap (boundaryIncl S n)).app d (p.app i x I hI) := by
  have := mono_boundaryIncl S n
  let p' := p.ofPull exists_boundaryIncl_eq_const
  have hbnd : ∀ {d : SimplexCategoryᵒᵖ} (x : ((overDiagram z).obj ⟨⟨0⟩⟩).left.obj d)
      (I : (out.{u} (0 : Fin (n + 2))).obj d) (hI : I ∈ (out.boundaryChains n).obj d),
      ∃ t, p.IsValueAlong x I t ∧ ζ.app d (x, I) = (e.pullMap (boundaryIncl S n)).app d t :=
    fun {d} x I hI => ⟨_, p.isValueAlong_boundaryMapAlong hp x ⟨I, hI⟩,
      congrArg (fun φ : _ ⊗ (out.boundaryChains.{u} n : SSet.{u}) ⟶ e.total =>
        φ.app d (x, ⟨I, hI⟩)) hζb⟩
  have hL : ((overDiagram z).obj ⟨⟨0⟩⟩).left ◁ (out.box n).ι ≫ ζ = p'.boxMap := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
    obtain ⟨x, I, hI⟩ := t
    refine PartialSystem.IsBoxValue.unique p' ?_ (p'.isBoxValue_boxMap x ⟨I, hI⟩)
    change p'.IsBoxValue x I (ζ.app d (x, I))
    obtain h | ⟨c, h₀, h₁, hc⟩ := hI
    · obtain ⟨t, ht, hLt⟩ := hbnd x I (Or.inl h)
      rw [ht.1 h] at hLt
      exact Or.inl ⟨h, hLt⟩
    · obtain ⟨t, ht, hLt⟩ := hbnd x I (Or.inr ⟨c, h₀, hc⟩)
      rw [ht.2 c h₀ hc] at hLt
      have hb := out.below_mem_proper_of_ne_last (Fin.zero_le c) h₁ I
      have heq := out.ofPath_toPath (Fin.zero_le c) I
      exact Or.inr ⟨c, h₀, hb, _, hc, congrArg ((e.pullMap (boundaryIncl S n)).app d)
        ((hp ⟨0⟩ ⟨c⟩ d _ x (heq ▸ hb)).trans (p.app_congr x heq _ _)), hLt⟩
  have hζ' : ζ ≫ e.proj = ((overDiagram z).obj ⟨⟨0⟩⟩).hom ⊗ₘ out.maxMap 0 := hζ
  let σ := p'.extend ζ hζ' hL
  have hσ : ∀ (i : Fin (n + 2)) (d : SimplexCategoryᵒᵖ)
      (x : ((overDiagram z).obj ⟨⟨i⟩⟩).left.obj d) (I : (out.{u} i).obj d)
      (hI : I ∈ (out.proper i).obj d),
      (σ.map i).app d (x, I) = (e.pullMap (boundaryIncl S n)).app d (p.app i x I hI) :=
    fun i d x I hI => p'.extend_map_app ζ hζ' hL i x I hI
  have hσ₀ : σ.map 0 = ζ := p'.extendMap_zero ζ
  have hq : IsCoCartesianSimplex ⦋n + 1⦌ ⟨e, _, σ⟩ := by
    refine ⟨he, fun i => isCoCartesianFibration_overDiagram z ⟨i⟩, fun i => ?_⟩
    by_cases hi : i = 0
    · subst hi
      exact hσ₀ ▸ hζc
    · rintro ⟨x, I⟩ hx
      have hI := out.mem_proper_of_ne_zero hi I
      exact Eq.mpr (congrArg (IsCoCartesianEdge e.proj) (hσ i _ x I hI))
        ((isCoCartesianEdge_app_iff_of_isPullback he (isPullback_pullMap e _) _).2
          (hpres i x I hI hx))
  refine ⟨σ, hq, toNerve_eq z σ hq fun a b d s x => σ.point_eq _ _ _ ?_, hσ⟩
  refine (hσ b.down d _ _ (out.single_mem_proper b.down d)).trans ?_
  by_cases hs : (out.ofPath a b).app d s ∈ (out.proper a.down).obj d
  · exact (congrArg _ (hp a b d s x hs)).trans (hσ a.down d x _ hs).symm
  · obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    dsimp only at hs ⊢
    obtain rfl : a = 0 := by_contra fun ha => hs (out.mem_proper_of_ne_zero ha _)
    by_cases hb : b = 0
    · subst hb
      refine absurd ?_ hs
      rw [out.eq_single _ (out.maxHom_ofPath s)]
      exact out.single_mem_proper 0 d
    · let I := (out.ofPath (ULift.up.{u} (0 : Fin (n + 2))) ⟨b⟩).app d s
      have hmax : ∀ j, out.maxHom I j = b := out.maxHom_ofPath s
      have hc : ∀ j, b ∈ out.mem I j := fun j => hmax j ▸ out.maxHom_mem I j
      obtain ⟨t, ht, hLt⟩ := hbnd x I (Or.inr ⟨b, hb, hc⟩)
      rw [ht.2 b hb hc] at hLt
      rw [hσ₀, hLt]
      refine congrArg _ ?_
      have habove : (out.above 0 b).app d I = out.single b d :=
        out.eq_single _ fun j => (out.maxHom_above I (hc j)).trans (hmax j)
      have hpath : (out.toPath 0 b (Fin.zero_le b)).app d I = s :=
        out.ofPath_injective ((out.ofPath_toPath (Fin.zero_le b) I).trans
          (out.below_of_forall_eq (Fin.zero_le b) I hmax))
      unfold PartialSystem.valueAlong
      rw [hpath]
      exact (p.app_congr _ habove _ _).symm

end InfinityCat.Straightening
