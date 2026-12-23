import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LeftLocalizationExistence

/-!
# Deformation retracts over invertible homotopies

Let `Y` be a simplicial set over a quasicategory `T` and `A` a simplicial subset with a
deformation `K` of `Y` into `A`, stationary on `A`, whose tracks go to invertible edges of `T`.
Then restriction to `A` is a trivial fibration on maps into every left fibration over `T`, although
the deformation retraction need not lie over `T`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

open SSet

/-- Restriction to a deformation retract is a trivial fibration on maps into a left fibration,
when the tracks of the deformation go to invertible edges of the base. -/
theorem restricts_of_deformation {T : SSet.{u}} [Quasicategory T] {Y : Over T}
    (A : Y.left.Subcomplex) (r : Y.left ⟶ (A : SSet.{u})) (K : Δ[1] ⊗ Y.left ⟶ Y.left)
    (h₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ K = 𝟙 _)
    (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ K = r ≫ A.ι)
    (hA : Δ[1] ◁ A.ι ≫ K = snd _ _ ≫ A.ι)
    (hinv : ∀ y : Y.left _⦋0⦌,
      T.IsInvertibleEdge (yonedaEquiv (lift (𝟙 Δ[1]) (const y) ≫ K ≫ Y.hom)))
    {V : Over T} (hV : leftFibrations V.hom) :
    Restricts (Over.homMk A.ι rfl : Over.mk (A.ι ≫ Y.hom) ⟶ Y) V := by
  refine restricts_of_boundary fun n => hasLiftingProperty_restr _ _ _ fun u₀ v₀ hu₀ hv₀ huv₀ => ?_
  let u : Y.left ⊗ (∂Δ[n] : SSet.{u}) ⟶ V.left := u₀
  let v : (A : SSet.{u}) ⊗ Δ[n] ⟶ V.left := v₀
  have hu : u ≫ V.hom = fst _ _ ≫ Y.hom := hu₀
  have hv : v ≫ V.hom = fst _ _ ≫ A.ι ≫ Y.hom := hv₀
  have huv : (A.ι ▷ _) ≫ u = ((A : SSet.{u}) ◁ ∂Δ[n].ι) ≫ v := huv₀
  let U : (Y.left ⊗ Δ[n] : SSet.{u}).Subcomplex := A.unionProd ∂Δ[n]
  let a : (U : SSet.{u}) ⟶ V.left := (Subcomplex.unionProd.isPushout A ∂Δ[n]).desc u v huv
  have ha₁ : Subcomplex.unionProd.ι₁ A ∂Δ[n] ≫ a = u := IsPushout.inl_desc _ _ _ _
  have ha₂ : Subcomplex.unionProd.ι₂ A ∂Δ[n] ≫ a = v := IsPushout.inr_desc _ _ _ _
  have ha : a ≫ V.hom = U.ι ≫ fst _ _ ≫ Y.hom := by
    apply (Subcomplex.unionProd.isPushout A ∂Δ[n]).hom_ext
    · rw [reassoc_of% ha₁, hu, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]
    · rw [reassoc_of% ha₂, hv, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc]
  let D : Δ[1] ⊗ (Y.left ⊗ Δ[n]) ⟶ Y.left ⊗ Δ[n] :=
    lift ((Δ[1] ◁ fst _ _) ≫ K) (snd _ _ ≫ snd _ _)
  have hρ : Subcomplex.range (Δ[1] ◁ U.ι ≫ D) ≤ U := by
    rintro m _ ⟨⟨t, ⟨y, hy⟩⟩, rfl⟩
    obtain hy | hy := (Subcomplex.mem_unionProd_iff A _ y).1 hy
    · exact (Subcomplex.mem_unionProd_iff A _ _).2 (Or.inl hy)
    · refine (Subcomplex.mem_unionProd_iff A _ _).2 (Or.inr ?_)
      have e : K.app m (t, y.1) = y.1 :=
        congrArg (fun f : Δ[1] ⊗ (A : SSet.{u}) ⟶ Y.left => f.app m (t, ⟨y.1, hy⟩)) hA
      exact (show K.app m (t, y.1) ∈ A.obj m by rw [e]; exact hy)
  have hρ₁ : Subcomplex.range ((r ≫ A.ι) ▷ Δ[n]) ≤ U := by
    rintro m _ ⟨⟨y, z⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff A _ _).2 (Or.inr (r.app m y).2)
  let ρ : Δ[1] ⊗ (U : SSet.{u}) ⟶ (U : SSet.{u}) := Subcomplex.lift _ hρ
  let ρ₁ : Y.left ⊗ Δ[n] ⟶ (U : SSet.{u}) := Subcomplex.lift _ hρ₁
  have hρι : ρ ≫ U.ι = Δ[1] ◁ U.ι ≫ D := Subcomplex.lift_ι _ _
  have hρ₁ι : ρ₁ ≫ U.ι = (r ≫ A.ι) ▷ Δ[n] := Subcomplex.lift_ι _ _
  have hDε : ∀ (ε : Fin 2) (f : Y.left ⟶ Y.left),
      lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 _) ≫ K = f →
      lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 _) ≫ D = f ▷ Δ[n] := fun ε f hf => by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_whiskerLeft_assoc, Category.id_comp, whiskerRight_fst,
        ← hf, ← Category.assoc (fst Y.left Δ[n]), comp_lift, comp_const, Category.comp_id]
    · rw [Category.assoc, lift_snd, lift_snd_assoc, Category.id_comp, whiskerRight_snd]
  have hU : ∀ ε : Fin 2, lift (const (stdSimplex.obj₀Equiv.symm ε)) U.ι =
      U.ι ≫ lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 (Y.left ⊗ Δ[n])) := fun ε => by
    rw [comp_lift, comp_const, Category.comp_id]
  obtain ⟨l, hlg, hlw, hl⟩ := hV.exists_homotopy_lift_one U (D ≫ fst _ _ ≫ Y.hom) (ρ ≫ a)
    (ρ₁ ≫ a) (by rw [Category.assoc, ha, reassoc_of% hρι])
    (by
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ a) ((cancel_mono U.ι).1 ?_)
      rw [Category.assoc, hρι, lift_whiskerLeft_assoc, Category.id_comp, Category.assoc, hρ₁ι,
        hU, Category.assoc, hDε 1 _ h₁])
    (by rw [Category.assoc, ha, reassoc_of% hρ₁ι, reassoc_of% (hDε 1 _ h₁)])
    (fun b => by
      have e : lift (𝟙 Δ[1]) (const b) ≫ D ≫ fst Y.left Δ[n] ≫ Y.hom =
          lift (𝟙 Δ[1]) (const ((fst Y.left Δ[n]).app _ b)) ≫ K ≫ Y.hom := by
        rw [← Category.assoc D, lift_fst, Category.assoc, lift_whiskerLeft_assoc, const_comp]
      rw [e]
      exact hinv _)
  let c := lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l
  have hc : U.ι ≫ c = a := by
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id,
      show lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) U.ι =
          lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ Δ[1] ◁ U.ι by
        rw [lift_whiskerLeft, Category.id_comp],
      Category.assoc, hlg, ← Category.assoc]
    refine (congrArg (· ≫ a) ((cancel_mono U.ι).1 ?_)).trans (Category.id_comp a)
    rw [Category.assoc, hρι, lift_whiskerLeft_assoc, Category.id_comp,
      hU, Category.assoc, hDε 0 _ h₀, id_whiskerRight]
    exact Category.comp_id _
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [Category.assoc, hl, reassoc_of% (hDε 0 _ h₀), id_whiskerRight, Category.id_comp]
  · change (Y.left ◁ ∂Δ[n].ι) ≫ c = u
    rw [← Subcomplex.unionProd.ι₁_ι_assoc A, hc, ha₁]
  · change (A.ι ▷ Δ[n]) ≫ c = v
    rw [← Subcomplex.unionProd.ι₂_ι_assoc A, hc, ha₂]

end InfinityCat.LeftLocalization
