import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.Representability.SquareExtension
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# Colimits lifted along a map over which the values are initial

A cocone in `T` whose diagram and vertex take values initial over `q : T ⟶ S` is a colimit
cocone as soon as its image in `S` is one: a boundary of cocones is filled below, and the filler
lifts, as every new simplex starts at one of those values.

## Main results

* `InfinityCat.IsInitialOver.exists_extension_ends`: extensions to cylinders, relative to a map.
* `InfinityCat.isColimitCocone_of_forall_isInitialOver`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {T S K : SSet.{u}} {q : T ⟶ S}

/-- A map on the side and the two ends of a cylinder extends over a given map to the base when
the values at the end `0` on the first vertices outside the side are initial over the base. -/
theorem IsInitialOver.exists_extension_ends {B : SSet.{u}} {A : B.Subcomplex}
    (G : (A : SSet.{u}) ⊗ Δ[1] ⟶ T) (g₀ g₁ : B ⟶ T) (H : B ⊗ Δ[1] ⟶ S)
    (h₀ : ι₀ ≫ G = A.ι ≫ g₀) (h₁ : ι₁ ≫ G = A.ι ≫ g₁) (hG : G ≫ q = A.ι ▷ Δ[1] ≫ H)
    (hg₀ : g₀ ≫ q = ι₀ ≫ H) (hg₁ : g₁ ≫ q = ι₁ ≫ H)
    (hfirst : ∀ (n : ℕ) (b : B _⦋n⦌), b ∉ A.obj (op ⦋n⦌) →
      IsInitialOver q (g₀.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b))) :
    ∃ F : B ⊗ Δ[1] ⟶ T, ι₀ ≫ F = g₀ ∧ ι₁ ≫ F = g₁ ∧ A.ι ▷ Δ[1] ≫ F = G ∧ F ≫ q = H := by
  obtain ⟨f, hS, hf₀, hf₁⟩ := exists_sideAndEnds_desc G g₀ g₁ h₀ h₁
  obtain ⟨F, hF, hFq⟩ := IsInitialOver.exists_extension (π := q) (sideAndEnds A)
    (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))) f H
    (sideAndEnds_hom_ext (by rw [reassoc_of% hS, hG, toSide_ι_assoc])
      (by rw [reassoc_of% hf₀, hg₀, toEnd_zero_ι_assoc])
      (by rw [reassoc_of% hf₁, hg₁, toEnd_one_ι_assoc]))
    fun n b _ hbA => by
      obtain ⟨b, t⟩ := b
      have hb : b ∉ A.obj _ ∧ t ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ :=
        ⟨fun h => hbA ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)),
          fun h => hbA ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))⟩
      convert hfirst _ b hb.1 using 1
      refine Eq.trans (congrArg (a₂ := (toEnd A 0).app _
          (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b)) (f.app _)
            (Subtype.ext (Prod.ext rfl ?_)))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hf₀ (op ⦋0⦌))
          (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b))
      refine stdSimplex.ext _ _ fun i => ?_
      exact (apply_eq_of_notMem_boundary hb.2).1
  exact ⟨F, by rw [← toEnd_zero_ι_assoc A F, hF, hf₀],
    by rw [← toEnd_one_ι_assoc A F, hF, hf₁], by rw [← toSide_ι_assoc A F, hF, hS], hFq⟩

/-- **Colimits from the base.** A cocone whose diagram and vertex take values that are initial
over `q` is a colimit cocone when its image under `q` is one. -/
theorem isColimitCocone_of_forall_isInitialOver (h : K ⊗ Δ[1] ⟶ T) {x : T _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x) (hd : ∀ j : K _⦋0⦌, IsInitialOver q ((ι₀ ≫ h).app _ j))
    (hxi : IsInitialOver q x) (H : IsColimitCocone (h ≫ q) (q.app _ x)) :
    IsColimitCocone h x := by
  obtain ⟨hxq, H⟩ := H
  refine ⟨hx, fun n σ hσ => ?_⟩
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
  have hGv := congrArg (fun s => s.1) hσ
  let b₀ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n 0
  -- the filler below
  let σ' : (∂Δ[n + 1] : SSet.{u}) ⟶ altSlice (ι₀ ≫ h ≫ q) :=
    altSlice.lift (G ≫ q) (v ≫ q) (by rw [reassoc_of% hG₀]) (by rw [reassoc_of% hG₁])
  have hσ' : σ'.app _ b₀ = altSlice.coconeVertex (h ≫ q) (q.app _ x) hxq := by
    refine altSlice.obj_ext ?_ ?_
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ q) (congrArg Prod.fst hGv)).trans (Category.assoc _ _ _))
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ q) (congrArg Prod.snd hGv)).trans (SSet.const_comp _ _))
  obtain ⟨τ, hτ⟩ := H n σ' hσ'
  obtain ⟨G', v', hG'₀, hG'₁, rfl⟩ := altSlice.exists_lift_eq τ
  rw [altSlice.comp_lift] at hτ
  obtain ⟨hG', hv'⟩ := altSlice.eq_of_lift_eq hτ
  -- the vertex of the filler
  have hv₀ : v.app _ b₀ = x := by
    have e : SSet.yonedaEquiv (SSet.yonedaEquiv.symm b₀ ≫ v) =
        SSet.yonedaEquiv (SSet.const x) := congrArg SSet.yonedaEquiv (congrArg Prod.snd hGv)
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at e
  obtain ⟨w, hw, hwq⟩ := hxi n v v' hv'.symm hv₀
  -- the cocone of the filler
  let B : SSet.{u} := K ⊗ Δ[n + 1]
  let A : B.Subcomplex := (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd K Δ[n + 1])
  let e : (A : SSet.{u}) ⟶ K ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (A.ι ≫ fst _ _) (Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro d _ ⟨y, rfl⟩
      exact y.2))
  have he : e ≫ (K ◁ (∂Δ[n + 1] : Subcomplex.{u} _).ι) = A.ι :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [e])
      (by rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc]; exact Subcomplex.lift_ι _ _)
  obtain ⟨F, hF₀, hF₁, hFA, -⟩ := IsInitialOver.exists_extension_ends (q := q)
    (e ▷ Δ[1] ≫ G) (fst K _ ≫ ι₀ ≫ h) (snd K _ ≫ w) G'
    (by
      rw [ι₀_comp_assoc, hG₀, ← Category.assoc e, ← he]
      simp)
    (by
      rw [ι₁_comp_assoc, hG₁, ← Category.assoc e, ← he]
      simp [← hw])
    (by rw [Category.assoc, ← hG', ← comp_whiskerRight_assoc, he])
    (by rw [hG'₀]; simp)
    (by rw [Category.assoc, hwq, hG'₁])
    (fun m b _ => hd _)
  refine ⟨altSlice.lift F w hF₀ hF₁, ?_⟩
  rw [altSlice.comp_lift]
  congr 1
  let c : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ (A : SSet.{u}) :=
    Subcomplex.lift (K ◁ (∂Δ[n + 1] : Subcomplex.{u} _).ι) (by
      rintro d _ ⟨y, rfl⟩
      exact (y.2 : (∂Δ[n + 1] : SSet.{u}).obj d).2)
  have hcA : c ≫ A.ι = K ◁ (∂Δ[n + 1] : Subcomplex.{u} _).ι := Subcomplex.lift_ι _ _
  have hce : c ≫ e = 𝟙 _ := by
    have : Mono (K ◁ (∂Δ[n + 1] : Subcomplex.{u} _).ι) := (NatTrans.mono_iff_mono_app _).2
      fun d => (mono_iff_injective _).2 fun a b e =>
        Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
    rw [← cancel_mono (K ◁ (∂Δ[n + 1] : Subcomplex.{u} _).ι), Category.assoc, he, hcA,
      Category.id_comp]
  rw [← hcA, comp_whiskerRight_assoc, hFA, ← comp_whiskerRight_assoc, hce]
  simp

end InfinityCat
