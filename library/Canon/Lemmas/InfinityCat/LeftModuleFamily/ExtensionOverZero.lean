import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.FibrewiseTrivialFibration
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.FreeLinear.VertexSkeleton
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Extensions that end over the set without points

In a symmetric monoidal infinity-category the objects over `{*}` form a contractible space.  So a
map given on a simplicial subset extends over a given map to pointed finite sets, if every simplex
outside the subset has its last vertex over `{*}`.

## Main results

* `InfinityCat.IsSymmetricMonoidal.rlp_fibre_zero`
* `InfinityCat.IsSymmetricMonoidal.exists_extension_over_zero`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty

namespace InfinityCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The objects over `{*}` form a contractible space. -/
theorem IsSymmetricMonoidal.rlp_fibre_zero (hq : IsSymmetricMonoidal q) {T : SSet.{u}}
    (hT : IsTerminal T) :
    (monomorphisms SSet.{u}).rlp (hT.from (fibre q (NFin.pt 0) : SSet.{u})) := by
  obtain ⟨F, -, hF⟩ := hq.segal 0
  have := hF.1
  let P : IsTerminal (∏ᶜ fun _ : Fin 0 => (fibre q (NFin.pt 1) : SSet.{u})) :=
    IsTerminal.ofUniqueHom (fun _ => Pi.lift fun k => k.elim0)
      fun _ _ => Limits.Pi.hom_ext _ _ fun k => k.elim0
  have : InnerFibration (Pi.lift F) := (quasicategory_iff_of_isTerminal _ P).1 inferInstance
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} _ => ?_⟩
  obtain ⟨σ, hσ, -⟩ := hF.exists_lift_boundary (fun x e _ _ => ⟨_, δ_comp_σ_succ_apply 0 x,
    SSet.yonedaEquiv.symm.injective (P.hom_ext _ _)⟩) a (P.from _) (P.hom_ext _ _)
  exact ⟨⟨⟨σ, hσ, hT.hom_ext _ _⟩⟩⟩

/-- A map given on a simplicial subset extends over a map to pointed finite sets when the new
vertices and the last vertices of the new simplices lie over `{*}`. -/
theorem IsSymmetricMonoidal.exists_extension_over_zero (hq : IsSymmetricMonoidal q)
    {B : SSet.{u}} (A : B.Subcomplex) (a : (A : SSet.{u}) ⟶ V) (v : B ⟶ NFin.{u})
    (hav : a ≫ q = A.ι ≫ v)
    (hlast : ∀ (n : ℕ) (b : B _⦋n⦌), b ∉ A.obj (op ⦋n⦌) →
      v.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op b) = NFin.pt 0) :
    ∃ l : B ⟶ V, A.ι ≫ l = a ∧ l ≫ q = v := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have h₀ := hq.rlp_fibre_zero terminalIsTerminal
  have hfib : (monomorphisms SSet.{u}).rlp (fibreMap q (Category.comp_id q) (NFin.pt 0)) := by
    intro X Y i hi
    have := h₀ i hi
    refine ⟨fun {σ τ} sq => ?_⟩
    have sq' : CommSq σ i (terminalIsTerminal.from _) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
    refine ⟨⟨⟨sq'.lift, sq'.fac_left, ?_⟩⟩⟩
    rw [← cancel_mono (fibre (𝟙 NFin.{u}) (NFin.pt 0)).ι]
    have h := fibre_ι_comp (𝟙 NFin.{u}) (NFin.pt 0)
    rw [Category.comp_id] at h
    rw [h, comp_const, comp_const]
  obtain ⟨g₀, hg₀⟩ : ∃ g : V _⦋0⦌, q.app _ g = NFin.pt 0 := by
    obtain ⟨F, -, hF⟩ := hq.segal 0
    obtain ⟨f, -, -⟩ := hF.2.2
    exact ⟨_, (vertex_mem_fibre_iff _ _ _).1
      (f.app (op ⦋0⦌) (SSet.yonedaEquiv (Pi.lift fun k : Fin 0 => k.elim0))).2⟩
  have hk : ∀ (k : B _⦋0⦌), k ∉ A.obj (op ⦋0⦌) → v.app _ k = NFin.pt 0 := fun k hk => by
    refine Eq.trans (congrArg (v.app _) ?_) (hlast 0 k hk)
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]
  obtain ⟨F, hF₁, hF₂, -⟩ := exists_lift_of_vertices_and_boundaries q A a v hav (fun _ => g₀)
    (fun k h => hg₀.trans (hk k h).symm) fun n b hb a' ha' _ => by
      refine exists_lift_simplex_of_fibre (qY := 𝟙 NFin.{u}) (qX := q) (Category.comp_id q) hc
        (isCoCartesianFibration_id _) (fun e _ => isCoCartesianEdge_id _) a' _ ha' ?_
      refine (congrArg (fun s => (monomorphisms SSet.{u}).rlp
        (fibreMap q (Category.comp_id q) s)) ?_).mpr hfib
      refine Eq.trans ?_ (hlast (n + 1) b hb)
      rw [Category.comp_id, NatTrans.comp_app_apply]
      exact congrArg (v.app _) (yonedaEquiv_symm_app_objEquiv_symm _ _)
  exact ⟨F, hF₁, hF₂⟩

end InfinityCat
