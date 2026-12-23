/-
The coskeleton of a Kan complex kills the homotopy in its own dimension.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyGroups
import Canon.Lemmas.InfinityCat.Boundary
import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Coskeleta of Kan complexes

* `FurtherTheory.bijective_coskUnit`: the map to the `N`-coskeleton is bijective up to degree `N`.
* `FurtherTheory.exists_extension_of_isCoskeletal`: extensions into a coskeletal target.
* `FurtherTheory.kanComplex_cosk`: the coskeleton of a Kan complex is a Kan complex.
* `FurtherTheory.subsingleton_pi_cosk`: its homotopy group in degree `N` is trivial.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory Simplicial Opposite

open scoped Topology

universe u

variable (N : ℕ) (X : SSet.{u})

/-- The map of a simplicial set to its coskeleton. -/
abbrev coskUnit : X ⟶ (SimplicialObject.cosk N).obj X :=
  (SimplicialObject.coskAdj N).unit.app X

/-- The map to the coskeleton is bijective in the degrees that are kept. -/
theorem bijective_coskUnit {k : ℕ} (hk : k ≤ N) :
    Function.Bijective ((coskUnit N X).app (op ⦋k⦌)) := by
  have h := (SimplicialObject.coskAdj N).left_triangle_components X
  have : IsIso ((SimplicialObject.truncation N).map (coskUnit N X)) :=
    IsIso.of_isIso_fac_right h
  exact (isIso_iff_bijective _).1 (inferInstanceAs (IsIso
    (((SimplicialObject.truncation N).map (coskUnit N X)).app
      (op (⟨⦋k⦌, hk⟩ : SimplexCategory.Truncated N)))))

/-- A coskeleton is coskeletal. -/
instance isCoskeletal_cosk : SimplicialObject.IsCoskeletal ((SimplicialObject.cosk N).obj X) N := by
  rw [SimplicialObject.isCoskeletal_iff_isIso]
  exact IsIso.of_isIso_fac_right (hh := IsIso.id _)
    ((SimplicialObject.coskAdj N).right_triangle_components ((SimplicialObject.truncation N).obj X))

variable {N} {X}

/-- A map into an `N`-coskeletal target extends along a map that is bijective up to degree `N`. -/
theorem exists_extension_of_isCoskeletal {A B : SSet.{u}} [SimplicialObject.IsCoskeletal X N]
    (i : A ⟶ B) (hi : ∀ k : ℕ, k ≤ N → Function.Bijective (i.app (op ⦋k⦌))) (σ : A ⟶ X) :
    ∃ τ : B ⟶ X, i ≫ τ = σ := by
  let L := (SimplexCategory.Truncated.inclusion N).op
  let e : ∀ K : SSet.{u}, (K ⟶ X) ≃ (L ⋙ K ⟶ L ⋙ X) := fun K ↦
    Functor.homEquivOfIsRightKanExtension X (𝟙 (L ⋙ X)) K
  have he : ∀ (K : SSet.{u}) (φ : K ⟶ X), e K φ = Functor.whiskerLeft L φ := fun K φ ↦ by
    simp [e, Functor.homEquivOfIsRightKanExtension]
  have : IsIso (Functor.whiskerLeft L i) := by
    have : ∀ d, IsIso ((Functor.whiskerLeft L i).app d) := by
      rintro ⟨⟨d, hd⟩⟩
      induction d using SimplexCategory.rec with | _ k =>
      rw [isIso_iff_bijective]
      exact hi k hd
    exact NatIso.isIso_of_isIso_app _
  refine ⟨(e B).symm (inv (Functor.whiskerLeft L i) ≫ e A σ), (e A).injective ?_⟩
  rw [he, Functor.whiskerLeft_comp, ← he B, Equiv.apply_symm_apply, IsIso.hom_inv_id_assoc]

/-- The inclusion of a horn is bijective below the dimension of its faces. -/
theorem bijective_horn_ι {m k : ℕ} (i : Fin (m + 1)) (h : k + 1 < m) :
    Function.Bijective ((Λ[m, i] : (Δ[m] : SSet.{u}).Subcomplex).ι.app (op ⦋k⦌)) := by
  refine ⟨fun a b hab => Subtype.ext hab, fun y => ⟨⟨y, ?_⟩, rfl⟩⟩
  rw [SSet.horn_obj_eq_univ i k h]
  exact Set.mem_univ y

/-- **The coskeleton of a Kan complex is a Kan complex.** -/
theorem kanComplex_cosk [SSet.KanComplex X] :
    SSet.KanComplex ((SimplicialObject.cosk N).obj X : SSet.{u}) := by
  refine SSet.KanComplex.iff.2 fun n i f hf => ?_
  rcases Nat.lt_or_ge N n with hn | hn
  · obtain ⟨σ, hσ⟩ := hf.exists_desc
    obtain ⟨τ, hτ⟩ := exists_extension_of_isCoskeletal (N := N)
      (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
      (fun k hk => bijective_horn_ι i (by omega)) σ
    exact ⟨τ, fun j hj => by rw [← hσ j hj, ← hτ, ← Category.assoc, SSet.horn.ι_ι]⟩
  · have hb := bijective_coskUnit N X hn
    choose x hx using fun j : Fin (n + 2) => fun hj : j ≠ i =>
      hb.2 (SSet.yonedaEquiv (f j hj))
    have hfx : ∀ j hj, SSet.yonedaEquiv.symm (x j hj) ≫ coskUnit N X = f j hj := fun j hj =>
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx])
    have hg : SSet.horn.IsCompatible (X := X) (i := i) fun j hj =>
        SSet.yonedaEquiv.symm (x j hj) := by
      cases n with
      | zero => trivial
      | succ n =>
        rw [SSet.horn.isCompatible_iff]
        intro j k hj hk hjk
        refine SSet.yonedaEquiv.injective ((bijective_coskUnit N X (by omega)).1 ?_)
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
          hfx, hfx, hf.δ_pred_comp j k hj hk hjk]
    obtain ⟨φ, hφ⟩ := hg.exists_lift_of_kanComplex
    exact ⟨φ ≫ coskUnit N X, fun j hj => by rw [← Category.assoc, hφ j hj, hfx]⟩

/-- **The `N`-coskeleton of a Kan complex has no homotopy in degree `N`.** -/
theorem subsingleton_pi_cosk [SSet.KanComplex X] {n : ℕ}
    (v : ((SimplicialObject.cosk (n + 1)).obj X : SSet.{u}) _⦋0⦌) :
    Subsingleton (π_ (n + 1) (SSet.toTop.obj ((SimplicialObject.cosk (n + 1)).obj X : SSet.{u}))
      (SSet.realizationPoint v)) := by
  have := kanComplex_cosk (N := n + 1) (X := X)
  suffices hker : ∀ s : {s : ((SimplicialObject.cosk (n + 1)).obj X : SSet.{u}) _⦋n + 1⦌ //
      SSet.IsSphere v s}, ∃ y : ((SimplicialObject.cosk (n + 1)).obj X : SSet.{u}) _⦋n + 2⦌,
        ((SimplicialObject.cosk (n + 1)).obj X : SSet.{u}).δ (Fin.last (n + 2)) y = s.1 ∧
          ∀ i, i ≠ Fin.last (n + 2) →
            ((SimplicialObject.cosk (n + 1)).obj X : SSet.{u}).δ i y =
              SSet.constSimplex v (n + 1) by
    obtain ⟨e⟩ := SSet.nonempty_pi_mulEquiv (n := n) (v := v) (Γ := PUnit.{u + 1})
      (fun _ => 1) (fun _ => ⟨⟨_, SSet.isSphere_constSimplex v n⟩, rfl⟩)
      (fun _ _ _ _ _ _ _ _ => rfl) fun s _ => hker s
    exact e.toEquiv.subsingleton
  intro s
  obtain ⟨τ, hτ⟩ := exists_extension_of_isCoskeletal (N := n + 1)
    (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι
    (fun k hk => InfinityCat.boundary_ι_app_bijective (by omega))
    (SSet.boundaryHom (fun g hg => s.2.map_eq g hg))
  have hδ : ∀ i, ((SimplicialObject.cosk (n + 1)).obj X : SSet.{u}).δ i (SSet.yonedaEquiv τ) =
      if ∀ x, Fin.succAbove i x ≠ Fin.last (n + 2) then
        ((SimplicialObject.cosk (n + 1)).obj X : SSet.{u}).map
          (SimplexCategory.δ i ≫ SimplexCategory.σ (Fin.last (n + 1))).op s.1
      else SSet.constSimplex v (n + 1) := fun i => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι, Category.assoc, hτ]
    rfl
  refine ⟨SSet.yonedaEquiv τ, ?_, fun i hi => ?_⟩
  · rw [hδ, if_pos fun x => Fin.succAbove_ne _ x,
      show SimplexCategory.δ (Fin.last (n + 2)) ≫ SimplexCategory.σ (Fin.last (n + 1)) = 𝟙 _ from
        SimplexCategory.δ_comp_σ_succ' (Fin.succ_last (n + 1)).symm]
    simp
  · rw [hδ, if_neg fun h' => ?_]
    obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hi.symm
    exact h' x hx

end FurtherTheory

end
