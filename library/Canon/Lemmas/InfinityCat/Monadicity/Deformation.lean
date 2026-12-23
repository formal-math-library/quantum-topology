/-
Transport along homotopies with prescribed coCartesian components, and extension along
deformation retractions.
-/
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.SectionColimit

/-!
# Relative Kan extensions along deformation retractions

For an inner fibration only the coCartesian lifts of the components of a homotopy are needed to
lift the homotopy.  Hence a family over `K` whose edges along a deformation of `K` into a
simplicial subset `Q` are coCartesian is initial over its restriction to `Q`: this is the
relative left Kan extension along `Q ⊆ K` in the case where the deformation exhibits `Q` as
coreflective (compare Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main results

* `InfinityCat.Monadicity.exists_lift_homotopy_of_components`: the lift of a homotopy.
* `InfinityCat.Monadicity.exists_extension_of_deformation`: the extension from a boundary.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Monadicity

variable {E S : SSet.{u}} {p : E ⟶ S} [InnerFibration p]

/-- A homotopy in the base that starts at the image of a map lifts to one that starts at the map
and has prescribed coCartesian edges over its components. -/
theorem exists_lift_homotopy_of_components {K : SSet.{u}} (a : K ⟶ E) (v : Δ[1] ⊗ K ⟶ S)
    (hv : a ≫ p = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ v) (e : K _⦋0⦌ → E _⦋1⦌)
    (he₁ : ∀ k, E.δ 1 (e k) = a.app _ k)
    (he₂ : ∀ k, p.app _ (e k) = SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ v))
    (he : ∀ k, IsCoCartesianEdge p (e k)) :
    ∃ l : Δ[1] ⊗ K ⟶ E, l ≫ p = v ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ l = a ∧
        ∀ k, SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ l) = e k := by
  let V := vertexSubcomplex K
  let vert {d : SimplexCategoryᵒᵖ} (y : (V : SSet.{u}).obj d) : K _⦋0⦌ :=
    K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op y.1
  have hvert : ∀ {d d' : SimplexCategoryᵒᵖ} (φ : d ⟶ d') (y : (V : SSet.{u}).obj d),
      vert ((V : SSet.{u}).map φ y) = vert y := fun {d d'} φ y => by
    obtain ⟨w, rfl⟩ := exists_eq_map_const y
    change K.map _ (K.map φ (K.map _ w)) = K.map _ (K.map _ w)
    simp only [← Functor.map_comp_apply]
    exact congrArg (fun ψ => K.map ψ w) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have hvert₀ : ∀ k, vert (d := op ⦋0⦌) ⟨k, mem_vertexSubcomplex k⟩ = k := fun k => by
    change K.map _ k = k
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]
  let g : Δ[1] ⊗ (V : SSet.{u}) ⟶ E :=
    { app := fun d => ↾fun x => (SSet.yonedaEquiv.symm (e (vert x.2))).app d x.1
      naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun x => by
        change (SSet.yonedaEquiv.symm (e (vert ((V : SSet.{u}).map φ x.2)))).app d' _ = _
        rw [hvert]
        exact NatTrans.naturality_apply (SSet.yonedaEquiv.symm (e (vert x.2))) φ x.1 }
  have hg : ∀ k, lift (𝟙 Δ[1]) (const (Y := (V : SSet.{u})) ⟨k, mem_vertexSubcomplex k⟩) ≫ g =
      SSet.yonedaEquiv.symm (e k) := fun k => by
    ext d t
    exact congrArg (fun w => (SSet.yonedaEquiv.symm (e w)).app d t)
      ((hvert (SimplexCategory.const d.unop ⦋0⦌ 0).op _).trans (hvert₀ k))
  have hcase : ∀ {d : SimplexCategoryᵒᵖ} (y : (V : SSet.{u}).obj d),
      y.1 = K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vert y) := fun {d} y => by
    obtain ⟨w, rfl⟩ := exists_eq_map_const y
    exact congrArg (fun w => K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op w)
      ((hvert (SimplexCategory.const d.unop ⦋0⦌ 0).op _).trans (hvert₀ w)).symm
  obtain ⟨l, hl, hl₀, hlv⟩ := exists_lift_homotopy_zero (p := p) V mem_vertexSubcomplex g a v
    (by
      ext d y
      change (SSet.yonedaEquiv.symm (e (vert y))).app d
        ((const (stdSimplex.obj₀Equiv.symm 0) : (V : SSet.{u}) ⟶ Δ[1]).app d y) = a.app d y.1
      rw [hcase y, NatTrans.naturality_apply a, ← he₁, ← yonedaEquiv_symm_app_zero,
        ← NatTrans.naturality_apply]
      rfl)
    (by
      ext d ⟨t, y⟩
      change p.app d ((SSet.yonedaEquiv.symm (e (vert y))).app d t) = v.app d (t, y.1)
      rw [show (t, y.1) = (lift (𝟙 (Δ[1] : SSet.{u})) (const (vert y))).app d t from
        Prod.ext rfl (hcase y)]
      have h : SSet.yonedaEquiv.symm (e (vert y)) ≫ p = lift (𝟙 Δ[1]) (const (vert y)) ≫ v := by
        rw [SSet.yonedaEquiv_symm_comp, he₂, Equiv.symm_apply_apply]
      exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ S => φ.app d t) h)
    hv fun n b _ _ => by
      rw [hg, Equiv.apply_symm_apply]
      exact he _
  refine ⟨l, hlv, hl₀, fun k => ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, ← hg k, ← hl]
  rfl

/-- **Extension along a deformation.** Let `d` deform `K` into the simplicial subset `Q`, keeping
`Q` inside itself.  A map given on `Q ⊗ Δ[n + 1]` and on `K ⊗ ∂Δ[n + 1]` extends over a given map
to the base as soon as, at the vertex `0`, it sends the edges of the deformation to coCartesian
edges. -/
theorem exists_extension_of_deformation {K : SSet.{u}} (Q : K.Subcomplex) (d : Δ[1] ⊗ K ⟶ K)
    (hd₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ d = 𝟙 K)
    (hd₀ : Subcomplex.range (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ d) ≤ Q)
    (hdQ : ∀ (m : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj m) (k : K.obj m),
      k ∈ Q.obj m → d.app m (t, k) ∈ Q.obj m)
    (n : ℕ) (u : (Subcomplex.unionProd Q ∂Δ[n + 1] : SSet.{u}) ⟶ E) (v : K ⊗ Δ[n + 1] ⟶ S)
    (huv : u ≫ p = (Subcomplex.unionProd Q ∂Δ[n + 1]).ι ≫ v)
    (hedge : ∀ k : K _⦋0⦌, IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (lift (𝟙 Δ[1]) (const k) ≫ d) (const (boundaryVertex n 0)) ≫
        Subcomplex.unionProd.ι₁ Q ∂Δ[n + 1] ≫ u))) :
    ∃ F : K ⊗ Δ[n + 1] ⟶ E, (Subcomplex.unionProd Q ∂Δ[n + 1]).ι ≫ F = u ∧ F ≫ p = v := by
  let A := Subcomplex.unionProd Q (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  have hA : ∀ b : (K ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ b).2 (Or.inl (by
      rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; exact Set.mem_univ _))
  let c : Δ[1] ⊗ (K ⊗ Δ[n + 1]) ⟶ K ⊗ Δ[n + 1] :=
    lift (Δ[1] ◁ fst _ _ ≫ d) (snd _ _ ≫ snd _ _)
  let z (Y : SSet.{u}) (i : Fin 2) : Y ⟶ Δ[1] ⊗ Y :=
    lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Y)
  have hc₁ : z _ 1 ≫ c = 𝟙 _ := by
    ext m ⟨k, t⟩
    · exact congrArg (fun φ : K ⟶ K => φ.app m k) hd₁
    · rfl
  let cA : Δ[1] ⊗ (A : SSet.{u}) ⟶ (A : SSet.{u}) :=
    Subcomplex.lift (Δ[1] ◁ A.ι ≫ c) (by
      rintro m _ ⟨⟨t, ⟨⟨k, x⟩, h⟩⟩, rfl⟩
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h | h
      · exact Or.inl h
      · exact Or.inr (hdQ m t k h))
  let r : K ⊗ Δ[n + 1] ⟶ (A : SSet.{u}) :=
    Subcomplex.lift (z _ 0 ≫ c) (by
      rintro m _ ⟨⟨k, x⟩, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (hd₀ m ⟨k, rfl⟩)))
  have hcA : cA ≫ A.ι = Δ[1] ◁ A.ι ≫ c := Subcomplex.lift_ι _ _
  have hr : r ≫ A.ι = z _ 0 ≫ c := Subcomplex.lift_ι _ _
  obtain ⟨l, hl, hl₀, hlv⟩ := exists_lift_homotopy_zero (p := p) A hA (cA ≫ u) (r ≫ u) (c ≫ v)
    (by
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ u) ((cancel_mono A.ι).1 ?_)
      rw [Category.assoc, Category.assoc, hcA, hr]
      ext m x <;> rfl)
    (by rw [Category.assoc, huv, reassoc_of% hcA])
    (by rw [Category.assoc, huv, reassoc_of% hr])
    (fun m b _ hb => by
      let w := (K ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b
      have h₀ : w.2 = (boundaryVertex.{u} n 0).1 := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
          by_contra h
          exact hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
        obtain ⟨j, hj⟩ := hs 0
        refine stdSimplex.ext _ _ fun i => ?_
        exact le_antisymm (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le j)).trans hj.le)
          (Fin.zero_le _)
      refine (congrArg (IsCoCartesianEdge p) (congrArg SSet.yonedaEquiv ?_)).mp (hedge w.1)
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ u) ((cancel_mono A.ι).1 ?_)
      rw [Category.assoc, Category.assoc, hcA, Subcomplex.unionProd.ι₁_ι]
      ext q t
      · rfl
      · change (Δ[n + 1] : SSet.{u}).map _ (boundaryVertex.{u} n 0).1 = (Δ[n + 1] : SSet.{u}).map _ w.2
        rw [h₀])
  refine ⟨z _ 1 ≫ l, ?_, ?_⟩
  · calc A.ι ≫ z _ 1 ≫ l = z _ 1 ≫ Δ[1] ◁ A.ι ≫ l := by
          rw [lift_whiskerLeft_assoc, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
            Category.id_comp]
      _ = z _ 1 ≫ cA ≫ u := by rw [hl]
      _ = u := by
          rw [← Category.assoc]
          refine (congrArg (· ≫ u) (?_ : z _ 1 ≫ cA = 𝟙 _)).trans (Category.id_comp u)
          refine (cancel_mono A.ι).1 ?_
          rw [Category.assoc, hcA, Category.id_comp]
          refine (?_ : _ = A.ι ≫ z _ 1 ≫ c).trans (by rw [hc₁, Category.comp_id])
          ext m x <;> rfl
  · rw [Category.assoc, hlv, ← Category.assoc, hc₁, Category.id_comp]

end InfinityCat.Monadicity
