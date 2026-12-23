import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.SSet.HomotopyEdge
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.SectionsSmall.Extensions
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Small fillers of pullbacks along inner fibrations

A pullback along an inner fibration of quasicategories with small fillers has small fillers: a
filler of a boundary is moved, relative to the boundary, over one of a small set of fillers in
the first factor, and then to one of a small set of lifts of that one.

## Main results

* `InfinityCat.HasSmallFillers.of_isPullback`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A pullback along an inner fibration of quasicategories with small fillers has small
fillers. -/
theorem HasSmallFillers.of_isPullback {P C E X : SSet.{u}} [Quasicategory C] [Quasicategory E]
    [Quasicategory X] {a : P ⟶ C} {b : P ⟶ E} {f : C ⟶ X} {g : E ⟶ X} [hg : InnerFibration g]
    (sq : IsPullback a b f g) (hC : HasSmallFillers.{w} C) (hE : HasSmallFillers.{w} E)
    (hX : HasSmallFillers.{w} X) : HasSmallFillers.{w} P := by
  have ha : InnerFibration a := Straightening.innerFibration_of_isPullback sq.flip hg
  have : Quasicategory P := SSet.quasicategory_of_innerFibration a
  intro n σ
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hA : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ A.obj (op ⦋0⦌) := fun v => by
    simp [A, boundary_obj_eq_univ]
  have hB : ∀ d, Small.{w} ((Δ[n + 1] : SSet.{u}).obj d) := fun d => by
    obtain ⟨⟨m⟩⟩ := d
    exact Countable.toSmall _
  obtain ⟨R, hR, hRσ, hRcov⟩ := hC n (σ ≫ a)
  choose S hS hSr hScov using fun r : R =>
    exists_small_lifts (p := g) hE hX hB A hA (σ ≫ b) (r.1 ≫ f)
  have : Small.{w} (Σ r : R, S r) := by
    have := hS
    infer_instance
  refine ⟨Set.range fun z : Σ r : R, S r => sq.lift z.1.1 z.2.1 (hSr z.1 _ z.2.2).2.symm,
    small_range _, ?_, fun φ hφ => ?_⟩
  · rintro _ ⟨⟨r, s⟩, rfl⟩
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, hRσ _ r.2]
    · rw [Category.assoc, sq.lift_snd]
      exact (hSr r _ s.2).1
  obtain ⟨r, hr, H, H₀, H₁, HA⟩ := hRcov (φ ≫ a) (by rw [← Category.assoc, hφ])
  -- move the second factor over `r`
  let w₀ : Δ[n + 1] ⟶ E := φ ≫ b
  let v : Δ[1] ⊗ Δ[n + 1] ⟶ X := lift (snd _ _) (fst _ _) ≫ H ≫ f
  obtain ⟨l, hlA, hl₀, hlv⟩ := exists_lift_homotopy_zero (p := g) A hA
    (snd _ _ ≫ A.ι ≫ w₀) w₀ v
    (by rw [lift_snd_assoc, Category.id_comp])
    (by
      ext d ⟨t, z⟩
      refine ((congrArg (fun ψ : P ⟶ X => ψ.app d (φ.app d z.1)) sq.w).symm.trans ?_)
      exact congrArg (f.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app HA d)
        ((z, t) : ((A : SSet.{u}) ⊗ Δ[1]).obj d)).symm)
    (by
      ext d z
      refine ((congrArg (fun ψ : P ⟶ X => ψ.app d (φ.app d z)) sq.w).symm.trans ?_)
      exact congrArg (f.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app H₀ d) z).symm)
    fun m z _ _ => isCoCartesianEdge_of_invStruct g ⟨(Edge.InvStruct.invStructId _).ofEq (by
      rw [← Category.assoc (lift _ _), lift_snd]
      exact ((congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans
        (SSet.yonedaEquiv_const_one _)).symm)⟩
  let l' : Δ[n + 1] ⊗ Δ[1] ⟶ E := lift (snd _ _) (fst _ _) ≫ l
  have hl'₀ : ι₀ ≫ l' = w₀ := by
    rw [← hl₀, ← Category.assoc, comp_lift, ι₀_snd, ι₀_fst]
  have hl'A : (A.ι ▷ Δ[1]) ≫ l' = fst _ _ ≫ A.ι ≫ w₀ := by
    ext d ⟨z, t⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hlA d)
      ((t, z) : (Δ[1] ⊗ (A : SSet.{u})).obj d)
  have hl'g : l' ≫ g = H ≫ f := by rw [Category.assoc, hlv]; rfl
  have hs₀ : A.ι ≫ ι₁ ≫ l' = σ ≫ b := by
    rw [← ι₁_comp_assoc, hl'A, ι₁_fst_assoc]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) hφ)
  have hs₁ : (ι₁ ≫ l') ≫ g = r ≫ f := by rw [Category.assoc, hl'g, ← Category.assoc, H₁]
  obtain ⟨s, hs, L, L₀, L₁, LA, Lg⟩ := hScov ⟨r, hr⟩ (ι₁ ≫ l') hs₀ hs₁
  refine ⟨_, ⟨⟨⟨r, hr⟩, ⟨s, hs⟩⟩, rfl⟩, RelHomotopic.trans hA
    (g := sq.lift r (ι₁ ≫ l') hs₁.symm) ⟨sq.lift H l' hl'g.symm, ?_, ?_, ?_⟩
    ⟨sq.lift (fst _ _ ≫ r) L (by rw [Category.assoc, Lg]), ?_, ?_, ?_⟩⟩
  all_goals refine sq.hom_ext ?_ ?_
  all_goals simp only [Category.assoc, sq.lift_fst, sq.lift_snd]
  · exact H₀
  · exact hl'₀
  · exact H₁
  · exact HA
  · exact hl'A
  · exact ι₀_fst_assoc _ _
  · exact L₀
  · exact ι₁_fst_assoc _ _
  · exact L₁
  · exact whiskerRight_fst_assoc _ _ _
  · exact LA

end InfinityCat
