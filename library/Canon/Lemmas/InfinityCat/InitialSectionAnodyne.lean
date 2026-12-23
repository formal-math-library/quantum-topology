import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Existence
import Canon.Lemmas.InfinityCat.RelativeAdjoint.InitialSquare

/-!
# Sections with relatively initial values are left anodyne

A map `π : P ⟶ K` with a choice, over every vertex of `K`, of a vertex of `P` initial over `π`
has a section with these values.  It is left adjoint to `π` over `K`, so it is left anodyne:
maps out of `P` into a left fibration are maps out of `K`.

## Main results

* `InfinityCat.IsInitialOver.exists_section`: the section.
* `InfinityCat.IsInitialOver.leftAnodyne_section`: it is left anodyne.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {P K : SSet.{u}} {π : P ⟶ K}

/-- A choice of vertices initial over `π` extends to a section of `π`. -/
theorem IsInitialOver.exists_section (m : K _⦋0⦌ → P _⦋0⦌) (hm : ∀ a, π.app _ (m a) = a)
    (hinit : ∀ a, IsInitialOver π (m a)) :
    ∃ s : K ⟶ P, s ≫ π = 𝟙 K ∧ ∀ a, s.app _ a = m a := by
  obtain ⟨f, hfc⟩ := exists_hom_vertexSubcomplex m
  obtain ⟨s, hs, hsπ⟩ := IsInitialOver.exists_extension (π := π) (vertexSubcomplex K)
    mem_vertexSubcomplex f (𝟙 K) (by
      ext d y
      obtain ⟨a, rfl⟩ := exists_eq_map_const y
      refine (congrArg (π.app d) (NatTrans.naturality_apply f _ _)).trans ?_
      rw [hfc, NatTrans.naturality_apply, hm]
      rfl)
    (fun n b _ _ => by rw [hfc]; exact hinit _)
  exact ⟨s, hsπ, fun a =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) ⟨a, mem_vertexSubcomplex a⟩).trans
      (hfc a)⟩

/-- **A section with values initial over `π` is left anodyne.** -/
theorem IsInitialOver.leftAnodyne_section {s : K ⟶ P} (hs : s ≫ π = 𝟙 K)
    (hinit : ∀ a, IsInitialOver π (s.app _ a)) : leftAnodyne s := by
  have : Mono s := mono_of_mono_fac hs
  let f : Fin 2 → (P ⟶ P) := ![π ≫ s, 𝟙 P]
  have hfπ : ∀ ε, f ε ≫ π = π := fun ε => by
    fin_cases ε
    · exact (Category.assoc _ _ _).trans (by rw [hs, Category.comp_id])
    · exact Category.id_comp _
  obtain ⟨g, hg, hgc⟩ := endsUnion.exists_desc s f (snd _ _ ≫ s) fun ε => by
    rw [lift_snd_assoc, Category.id_comp]
    fin_cases ε
    · exact (by rw [reassoc_of% hs] : s = s ≫ π ≫ s)
    · exact (Category.comp_id s).symm
  have hgπ : g ≫ π = (endsUnion s).ι ≫ snd _ _ ≫ π := endsUnion.hom_ext s
    (fun ε => by
      rw [← Category.assoc, hg, hfπ, ← Category.assoc, endsUnion.ofEnd_ι, lift_snd_assoc,
        Category.id_comp])
    (by rw [← Category.assoc, hgc, ← Category.assoc _ (endsUnion s).ι, endsUnion.ofCylinder_ι,
      Category.assoc, hs, Category.comp_id, whiskerLeft_snd_assoc, hs, Category.comp_id])
  have hvert : ∀ b : (Δ[1] ⊗ P : SSet.{u}) _⦋0⦌, b ∈ (endsUnion s).obj (op ⦋0⦌) := fun b => by
    obtain ⟨ε, a, rfl⟩ := exists_endIncl_eq b
    match ε with
    | 0 => exact Or.inl (Or.inl ⟨a, rfl⟩)
    | 1 => exact Or.inl (Or.inr ⟨a, rfl⟩)
  obtain ⟨Φ, hΦ, -⟩ := IsInitialOver.exists_extension (π := π) (endsUnion s) hvert g
    (snd _ _ ≫ π) hgπ fun n b _ hb => by
      let a := P.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b.2
      have e : (⟨_, hvert _⟩ : (endsUnion s : SSet.{u}) _⦋0⦌) = (endsUnion.ofEnd s 0).app _ a :=
        Subtype.ext (first_eq_zero_of_notMem_endsUnion s b hb)
      refine (congrArg (fun z => IsInitialOver π (g.app _ z)) e).mpr ?_
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hg 0) (op ⦋0⦌)) a
      exact (congrArg (IsInitialOver π) h).mpr (hinit _)
  have hend : ∀ ε, endIncl ε P ≫ Φ = f ε := fun ε => by
    rw [← endsUnion.ofEnd_ι s ε, Category.assoc, hΦ, hg]
  have hcyl : (Δ[1] : SSet.{u}) ◁ s ≫ Φ = snd _ _ ≫ s := by
    rw [← endsUnion.ofCylinder_ι s, Category.assoc, hΦ, hgc]
  refine SSet.leftAnodyne_of_deformation s π ((β_ P Δ[1]).hom ≫ Φ) (fst _ _) ?_ ?_ ?_
  · refine Eq.trans ?_ (hend 0)
    rw [← Category.assoc]
    rfl
  · refine Eq.trans ?_ (hend 1)
    rw [← Category.assoc]
    rfl
  · rw [BraidedCategory.braiding_naturality_left_assoc, hcyl, braiding_hom_snd_assoc]

end InfinityCat
