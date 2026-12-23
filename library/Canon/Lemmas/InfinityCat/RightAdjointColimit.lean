import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.RelativeCylinderLift

/-!
# Functors given by a correspondence preserve colimits

Let `Z` lie over `C` and over `D`, let `f : A ⟶ Z` have values initial over `C`, and let every
vertex of `D` lie under a vertex of `Z` that is final over `D`.  Then a cocone in `A` that becomes a
colimit cocone in `C` becomes one in `D`: a boundary in the slice under the diagram in `D` is
lifted to `Z`, filled in `C`, and the filler is lifted back.  With a section `f` over `C` this is
the way in which left adjoints preserve colimits (Lurie, *Higher topos theory*, Proposition
5.2.3.5).

## Main results

* `InfinityCat.IsColimitCocone.of_correspondence`: colimit cocones in `C` become ones in `D`.
* `InfinityCat.IsColimitCocone.map_of_correspondence`: colimit cocones are preserved.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A C D Z K : SSet.{u}}

/-- A map out of the boundary of a simplex lifts with prescribed value at the vertex `0` if all
vertices of the base lie under vertices that are final over it. -/
theorem exists_boundary_apex_lift {b : Z ⟶ D}
    (hg : ∀ y, ∃ z, b.app _ z = y ∧ IsFinalOver b z) {n : ℕ} (v : (∂Δ[n + 1] : SSet.{u}) ⟶ D)
    (z₀ : Z _⦋0⦌) (hz : b.app _ z₀ = v.app _ (boundaryVertex n 0)) :
    ∃ vZ : (∂Δ[n + 1] : SSet.{u}) ⟶ Z, vZ ≫ b = v ∧ vZ.app _ (boundaryVertex n 0) = z₀ ∧
      ∀ i, i ≠ boundaryVertex n 0 → IsFinalOver b (vZ.app _ i) := by
  classical
  choose g hgb hgfin using hg
  let m : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ → Z _⦋0⦌ := fun i =>
    if i = boundaryVertex n 0 then z₀ else g (v.app _ i)
  obtain ⟨vZ, hvZ, hvZb⟩ := IsFinalOver.exists_extension_vertices (π := b) m v (fun i => by
      by_cases hi : i = boundaryVertex n 0
      · simp only [m, if_pos hi]
        rw [hi, hz]
      · simp only [m, if_neg hi]
        exact hgb _)
    fun k s hs => by
      have : (∂Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))).op s ≠ boundaryVertex n 0 := by
        intro he
        have hlast : s.1 (Fin.last (k + 1)) = 0 :=
          congrArg (fun t : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ => t.1 0) he
        have hall : ∀ l, s.1 l = 0 := fun l => le_antisymm
          (((stdSimplex.asOrderHom s.1).monotone (Fin.le_last l)).trans hlast.le) (Fin.zero_le _)
        refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 hs ?_
        have e : s = (∂Δ[n + 1] : SSet.{u}).map
            (SimplexCategory.σ (0 : Fin (k + 1))).op
              ((∂Δ[n + 1] : SSet.{u}).δ 0 s) :=
          Subtype.ext (stdSimplex.ext _ _ fun l => (hall l).trans (hall _).symm)
        rw [e]
        exact σ_mem_degenerate _ _ _
      simp only [m, if_neg this]
      exact hgfin _
  refine ⟨vZ, hvZb, (hvZ _).trans (if_pos rfl), fun i hi => ?_⟩
  rw [hvZ]
  simp only [m, if_neg hi]
  exact hgfin _

/-- A cylinder in `D` on the product with a boundary lifts, over a given cylinder at its vertex
`0`, when the apex has final values at the other vertices. -/
theorem exists_boundary_cylinder_lift {b : Z ⟶ D} {n : ℕ}
    (G : (K ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ D) (g₀ : K ⟶ Z)
    (vZ : (∂Δ[n + 1] : SSet.{u}) ⟶ Z) (h : K ⊗ Δ[1] ⟶ Z) (h₀ : ι₀ ≫ h = g₀)
    (h₁ : ι₁ ≫ h = SSet.const (vZ.app _ (boundaryVertex n 0)))
    (hG₀ : (fst _ _ ≫ g₀) ≫ b = ι₀ ≫ G) (hG₁ : (snd _ _ ≫ vZ) ≫ b = ι₁ ≫ G)
    (hh : (fst K Δ[0] ▷ Δ[1]) ≫ h ≫ b =
      ((K ◁ SSet.yonedaEquiv.symm (boundaryVertex n 0)) ▷ Δ[1]) ≫ G)
    (hfin : ∀ i, i ≠ boundaryVertex n 0 → IsFinalOver b (vZ.app _ i)) :
    ∃ GZ : (K ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ Z, ι₀ ≫ GZ = fst _ _ ≫ g₀ ∧
      ι₁ ≫ GZ = snd _ _ ≫ vZ ∧ GZ ≫ b = G ∧
      ((K ◁ SSet.yonedaEquiv.symm (boundaryVertex n 0)) ▷ Δ[1]) ≫ GZ =
        (fst K Δ[0] ▷ Δ[1]) ≫ h := by
  let i0 : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n 0
  let S : (K ⊗ (∂Δ[n + 1] : SSet.{u})).Subcomplex :=
    ((stdSimplex.face {0} : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage ∂Δ[n + 1].ι).preimage
      (snd K _)
  have hS : ∀ (k : SimplexCategoryᵒᵖ) (c : (∂Δ[n + 1] : SSet.{u}).obj k),
      c.1 ∈ (stdSimplex.face {0} : (Δ[n + 1] : SSet.{u}).Subcomplex).obj k →
        c = (∂Δ[n + 1] : SSet.{u}).map (SimplexCategory.const k.unop ⦋0⦌ 0).op i0 := by
    rintro ⟨⟨q⟩⟩ c hc
    exact Subtype.ext (stdSimplex.ext _ _ fun l =>
      Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ c.1).1 hc l))
  obtain ⟨GZ, hGS, hGZ₀, hGZ₁, hGZb⟩ := IsFinalOver.exists_cylinder_lift S
    (((S.ι ≫ fst _ _) ▷ Δ[1]) ≫ h) (g₀ := fst _ _ ≫ g₀) (g₁ := snd _ _ ≫ vZ)
    (by rw [ι₀_comp_assoc, h₀, Category.assoc])
    (by
      rw [ι₁_comp_assoc, h₁, comp_const]
      ext k ⟨⟨c, d⟩, hd⟩
      refine Eq.trans ?_ (congrArg (vZ.app k) (hS k d hd)).symm
      exact (NatTrans.naturality_apply vZ _ i0).symm) G
    (by
      ext k ⟨⟨⟨c, d⟩, hd⟩, t⟩
      refine Eq.trans ?_ (congrArg (fun e => G.app k ((c, e), t)) (hS k d hd)).symm
      exact congrArg (fun φ => φ.app k ((c, (Δ[0] : SSet.{u}).map
        (SimplexCategory.const k.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)), t)) hh)
    hG₀ hG₁ fun k c hc => hfin _ fun he => hc (by
      change c.2.1 ∈ (stdSimplex.face {0} : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋k⦌)
      rw [stdSimplex.mem_face_iff]
      have hlast : c.2.1 (Fin.last k) = 0 :=
        congrArg (fun t : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ => t.1 0) he
      exact fun l => Finset.mem_singleton.2 (le_antisymm
        (((stdSimplex.asOrderHom c.2.1).monotone (Fin.le_last l)).trans hlast.le)
        (Fin.zero_le _)))
  refine ⟨GZ, hGZ₀, hGZ₁, hGZb, ?_⟩
  ext ⟨⟨q⟩⟩ ⟨⟨c, d⟩, t⟩
  have hd : (SSet.yonedaEquiv.symm i0).app (op ⦋q⦌) d ∈
      ((stdSimplex.face {0} : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage
        ∂Δ[n + 1].ι).obj (op ⦋q⦌) := by
    change _ ∈ (stdSimplex.face {0} : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋q⦌)
    rw [stdSimplex.mem_face_iff]
    exact fun l => Finset.mem_singleton.2 rfl
  exact congrArg (fun φ => φ.app (op ⦋q⦌) (⟨(c, _), hd⟩, t)) hGS

/-- Let `f` have values initial over `C` in a simplicial set over `C` and `D` with enough vertices
final over `D`.  Then a cocone that becomes a colimit cocone in `C` becomes one in `D`. -/
theorem IsColimitCocone.of_correspondence (a : Z ⟶ C) (b : Z ⟶ D) (f : A ⟶ Z)
    (hf : ∀ x, IsInitialOver a (f.app _ x)) (hg : ∀ y, ∃ z, b.app _ z = y ∧ IsFinalOver b z)
    {h : K ⊗ Δ[1] ⟶ A} {x : A _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hh : IsColimitCocone (h ≫ f ≫ a) ((f ≫ a).app _ x)) :
    IsColimitCocone (h ≫ f ≫ b) ((f ≫ b).app _ x) := by
  let p : K ⟶ A := ι₀ ≫ h
  have hxC : ι₁ ≫ h ≫ f ≫ a = SSet.const ((f ≫ a).app _ x) := by
    rw [← Category.assoc, hx, const_comp]
  have hxF : ι₁ ≫ h ≫ f ≫ b = SSet.const ((f ≫ b).app _ x) := by
    rw [← Category.assoc, hx, const_comp]
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (p := p ≫ f ≫ b) (h ≫ f ≫ b) _
    (Category.assoc _ _ _).symm hxF).2 fun n σ hσ => ?_
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
  let i0 : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n 0
  have hv0 : v.app _ i0 = (f ≫ b).app _ x := by
    have e : SSet.yonedaEquiv.symm i0 ≫ v = SSet.const ((f ≫ b).app _ x) :=
      congrArg (fun t : (altSlice (p ≫ f ≫ b)) _⦋0⦌ => t.1.2) hσ
    rw [← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv.eq_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply] at e
    exact e
  have hG00 : ((K ◁ SSet.yonedaEquiv.symm i0) ▷ Δ[1]) ≫ G =
      (fst K Δ[0] ▷ Δ[1]) ≫ h ≫ f ≫ b :=
    congrArg (fun t : (altSlice (p ≫ f ≫ b)) _⦋0⦌ => t.1.1) hσ
  -- lift the boundary to `Z`
  obtain ⟨vZ, hvZb, hvZ0, hvfin⟩ := exists_boundary_apex_lift hg v (f.app _ x) hv0.symm
  obtain ⟨GZ, hGZ₀, hGZ₁, hGZb, hGZ00⟩ := exists_boundary_cylinder_lift (b := b) G (p ≫ f) vZ
    (h ≫ f) (Category.assoc _ _ _).symm
    (by rw [← Category.assoc, hx, const_comp, hvZ0])
    (by rw [hG₀, Category.assoc, Category.assoc])
    (by rw [hG₁, Category.assoc, hvZb])
    (by rw [Category.assoc h, hG00]) hvfin
  -- fill in `C`
  have hB₀ : ι₀ ≫ GZ ≫ a = fst _ _ ≫ p ≫ f ≫ a := by
    rw [← Category.assoc, hGZ₀, Category.assoc, Category.assoc]
  have hB₁ : ι₁ ≫ GZ ≫ a = snd _ _ ≫ vZ ≫ a := by
    rw [← Category.assoc, hGZ₁, Category.assoc]
  obtain ⟨τ, hτ⟩ := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (p := p ≫ f ≫ a)
    (h ≫ f ≫ a) _ (Category.assoc _ _ _).symm hxC).1
    hh n (altSlice.lift (GZ ≫ a) (vZ ≫ a) hB₀ hB₁) (by
      refine altSlice.obj_ext ?_ ?_
      · change ((K ◁ SSet.yonedaEquiv.symm i0) ▷ Δ[1]) ≫ GZ ≫ a =
          (fst K Δ[0] ▷ Δ[1]) ≫ h ≫ f ≫ a
        rw [← Category.assoc, hGZ00, Category.assoc, Category.assoc]
      · change SSet.yonedaEquiv.symm i0 ≫ vZ ≫ a = SSet.const ((f ≫ a).app _ x)
        rw [← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv.eq_symm_apply, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply, comp_app, ConcreteCategory.comp_apply, hvZ0]
        rfl)
  obtain ⟨U, w, hU₀, hU₁, rfl⟩ := altSlice.exists_lift_eq τ
  rw [altSlice.comp_lift] at hτ
  obtain ⟨hUG, hwv⟩ := altSlice.eq_of_lift_eq hτ
  -- lift the filler
  obtain ⟨wZ, hwZ, hwZa⟩ := IsInitialOver.exists_extension (π := a) ∂Δ[n + 1]
    (fun d => by simp [boundary_obj_eq_univ]) vZ w hwv.symm fun k s _ hsA => by
      have hfirst : s 0 = 0 := by
        have hsurj : Function.Surjective (stdSimplex.asOrderHom s) := by
          by_contra h
          exact hsA h
        obtain ⟨j, hj⟩ := hsurj 0
        exact le_antisymm
          (((stdSimplex.asOrderHom s).monotone (Fin.zero_le j)).trans hj.le) (Fin.zero_le _)
      refine Eq.mpr (congrArg (IsInitialOver a) ?_) (hf x)
      refine Eq.trans ?_ hvZ0
      exact congrArg (vZ.app _) (Subtype.ext (stdSimplex.ext _ _ fun _ => hfirst))
  let S₃ : (K ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage (snd K _)
  let r : (S₃ : SSet.{u}) ⟶ K ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (S₃.ι ≫ fst _ _) (Subcomplex.lift (S₃.ι ≫ snd _ _) (by
      rintro k _ ⟨y, rfl⟩
      exact y.2))
  have hr : r ≫ (K ◁ ∂Δ[n + 1].ι) = S₃.ι := rfl
  obtain ⟨UZ, hUZS, hUZ₀, hUZ₁, hUZa⟩ := IsInitialOver.exists_cylinder_lift (π := a) S₃
    ((r ▷ Δ[1]) ≫ GZ) (g₀ := fst _ _ ≫ p ≫ f) (g₁ := snd _ _ ≫ wZ)
    (by rw [ι₀_comp_assoc, hGZ₀]; rfl) (by rw [ι₁_comp_assoc, hGZ₁, ← hwZ]; rfl) U
    (by rw [Category.assoc, ← hUG, ← comp_whiskerRight_assoc, hr])
    (by rw [hU₀, Category.assoc, Category.assoc])
    (by rw [hU₁, Category.assoc, hwZa])
    fun k c _ => hf _
  refine ⟨altSlice.lift (UZ ≫ b) (wZ ≫ b) ?_ ?_, ?_⟩
  · rw [← Category.assoc, hUZ₀, Category.assoc, Category.assoc]
  · rw [← Category.assoc, hUZ₁, Category.assoc]
  · rw [altSlice.comp_lift]
    congr 1
    · rw [← hGZb]
      ext k ⟨⟨c, d⟩, t⟩
      exact congrArg (fun φ => b.app k (φ.app k (⟨(c, d.1), d.2⟩, t))) hUZS
    · rw [← Category.assoc, hwZ, hvZb]

/-- A map `F : C ⟶ D` that is given by initial vertices over `C` of a simplicial set over `C` and
`D` with enough vertices final over `D` carries colimit cocones to colimit cocones. -/
theorem IsColimitCocone.map_of_correspondence (a : Z ⟶ C) (b : Z ⟶ D) {F : C ⟶ D} (f : C ⟶ Z)
    (hfa : f ≫ a = 𝟙 C) (hfb : f ≫ b = F) (hf : ∀ x, IsInitialOver a (f.app _ x))
    (hg : ∀ y, ∃ z, b.app _ z = y ∧ IsFinalOver b z)
    {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : IsColimitCocone h x) :
    IsColimitCocone (h ≫ F) (F.app _ x) := by
  subst hfb
  refine .of_correspondence a b f hf hg hh.1 ?_
  rwa [hfa, Category.comp_id]

end InfinityCat
