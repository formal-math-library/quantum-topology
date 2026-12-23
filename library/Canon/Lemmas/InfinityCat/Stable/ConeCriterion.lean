import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension

/-!
# Colimit cocones give initial extensions

Let a simplicial set `B` contract onto a vertex `v` by `θ : B ⊗ Δ[1] ⟶ B`, let `S ⊆ B` be a
simplicial subset such that the simplices outside it end at `v`, and let `z : B ⟶ C` be a diagram
in a quasicategory whose cocone on `S` obtained from `θ` is a colimit cocone.  Then `z` is an
initial extension of its restriction to `S`.  For the square this passes from the fat cocones on
the span to squares.

## Main results

* `InfinityCat.isInitialExtension_of_isColimitCocone`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {B C : SSet.{u}}

/-- A homotopy of shapes, carried along a second factor. -/
noncomputable def thickenedHomotopy (θ : B ⊗ Δ[1] ⟶ B) (T : SSet.{u}) :
    (B ⊗ T) ⊗ Δ[1] ⟶ B ⊗ T :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ θ) (fst _ _ ≫ snd _ _)

/-- A diagram whose cocone from a contraction onto the missing vertex is a colimit cocone is an
initial extension of its restriction. -/
theorem isInitialExtension_of_isColimitCocone [Quasicategory C] (S : B.Subcomplex) (v : B _⦋0⦌)
    (θ : B ⊗ Δ[1] ⟶ B) (hθ₀ : ι₀ ≫ θ = 𝟙 B) (hθ₁ : ι₁ ≫ θ = const v)
    (hθv : θ.app (op ⦋1⦌) (B.σ 0 v, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = B.σ 0 v)
    (hlast : ∀ (m : ℕ) (b : B _⦋m⦌), b ∉ S.obj (op ⦋m⦌) →
      B.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op b = v)
    (z : B ⟶ C) (h : IsColimitCocone ((S.ι ▷ Δ[1]) ≫ θ ≫ z) (z.app _ v)) :
    IsInitialExtension S.ι z := by
  rw [isInitialExtension_iff_unionProd]
  intro n f hf
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let σ : B ⊗ (D : SSet.{u}) ⟶ C := Subcomplex.unionProd.ι₁ S D ≫ f
  let a : (S : SSet.{u}) ⊗ Δ[n + 1] ⟶ C := Subcomplex.unionProd.ι₂ S D ≫ f
  have hσa : S.ι ▷ (D : SSet.{u}) ≫ σ = (S : SSet.{u}) ◁ D.ι ≫ a := by
    simpa using (Subcomplex.unionProd.isPushout S D).toCommSq.w =≫ f
  have hσ₀ : lift (𝟙 B) (const (boundaryVertex n 0)) ≫ σ = z := hf
  let G : ((S : SSet.{u}) ⊗ (D : SSet.{u})) ⊗ Δ[1] ⟶ C :=
    (S.ι ▷ (D : SSet.{u})) ▷ Δ[1] ≫ thickenedHomotopy θ (D : SSet.{u}) ≫ σ
  have e₀ : ∀ d (b : B.obj d), θ.app d (b, endSimplex d 0) = b := fun d b =>
    congrArg (fun φ : B ⟶ B => φ.app d b) hθ₀
  have e₁ : ∀ d (b : B.obj d), θ.app d (b, endSimplex d 1) =
      (const v : B ⟶ B).app d b := fun d b => congrArg (fun φ : B ⟶ B => φ.app d b) hθ₁
  obtain ⟨F, w, hFG, hwv, hF₀, hF₁⟩ := exists_cone_extension a G
    (lift (const v) (𝟙 _) ≫ σ)
    (by
      ext d ⟨s, y⟩
      refine Eq.trans ?_ (congrArg (fun φ : (S : SSet.{u}) ⊗ (D : SSet.{u}) ⟶ C =>
        φ.app d (s, y)) hσa)
      exact congrArg (σ.app d) (Prod.ext (e₀ d s.1) rfl))
    (by
      ext d ⟨s, y⟩
      exact congrArg (σ.app d) (Prod.ext (e₁ d s.1) rfl))
    (by
      convert h using 1
      · ext d ⟨s, r⟩
        exact congrArg (fun φ : B ⟶ C => φ.app d (θ.app d (s.1, r))) hσ₀
      · refine Eq.trans ?_ (congrArg (fun φ : B ⟶ C => φ.app _ v) hσ₀)
        have hc : ∀ {P Q : SSet.{u}} (q : Q _⦋0⦌) (p : P _⦋0⦌), (const q : P ⟶ Q).app _ p = q :=
          fun q p => SSet.const_app_vertex q p
        exact congrArg (σ.app _) (Prod.ext (hc v (boundaryVertex n 0))
          (hc (boundaryVertex n 0) v).symm))
  let U : (B ⊗ Δ[n + 1] : SSet.{u}).Subcomplex := S.unionProd D
  obtain ⟨H, hH₁, hH₂⟩ : ∃ H : (U : SSet.{u}) ⊗ Δ[1] ⟶ C,
      Subcomplex.unionProd.ι₁ S D ▷ Δ[1] ≫ H = thickenedHomotopy θ (D : SSet.{u}) ≫ σ ∧
        Subcomplex.unionProd.ι₂ S D ▷ Δ[1] ≫ H = F := by
    have sq := (Subcomplex.unionProd.isPushout S D).map (tensorRight (Δ[1] : SSet.{u}))
    exact ⟨sq.desc _ _ hFG.symm, sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩
  have hA : ∀ x : (B ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, x ∈ U.obj (op ⦋0⦌) := fun x =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [D, boundary_obj_eq_univ]))
  obtain ⟨K, hK, -⟩ := exists_cylinder_extension U hA H (snd _ _ ≫ w)
    ((Subcomplex.unionProd.isPushout S D).hom_ext
      (by
        rw [← ι₁_comp_assoc, hH₁, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_snd_assoc, hwv]
        ext d ⟨b, y⟩
        exact congrArg (σ.app d) (Prod.ext (e₁ d b) rfl))
      (by
        rw [← ι₁_comp_assoc, hH₂, hF₁, Subcomplex.unionProd.ι₂_ι_assoc]
        ext d ⟨s, y⟩
        rfl))
    (fun m b _ hb => by
      obtain ⟨-, hbS⟩ := not_or.1 fun e => hb ((Subcomplex.mem_unionProd_iff S D b).2 e)
      have hv := hlast (m + 1) b.1 hbS
      let q : (D : SSet.{u}) _⦋0⦌ :=
        ⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.2,
          by simp [D, boundary_obj_eq_univ]⟩
      refine ⟨(Edge.InvStruct.invStructId (σ.app _ (v, q))).ofEq ?_⟩
      rw [Edge.id_edge]
      have e : ∀ (x : (U : SSet.{u}) _⦋0⦌), x.1.1 = v → x.1.2 = q.1 →
          SSet.yonedaEquiv (lift (const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H) =
            C.σ 0 (σ.app _ (v, q)) := by
        rintro ⟨⟨x₁, x₂⟩, hx⟩ (rfl : x₁ = v) (rfl : x₂ = q.1)
        refine Eq.trans ?_ (NatTrans.naturality_apply σ (SimplexCategory.σ (0 : Fin 1)).op _)
        have := congrArg (fun φ : (B ⊗ (D : SSet.{u})) ⊗ Δ[1] ⟶ C => φ.app (op ⦋1⦌)
          (((B ⊗ (D : SSet.{u})) : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (x₁, q),
            SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) hH₁
        refine Eq.trans ?_ (this.trans (congrArg (σ.app (op ⦋1⦌)) (Prod.ext ?_ ?_)))
        · rfl
        · exact (congrArg (fun φ => θ.app (op ⦋1⦌) (B.map (Quiver.Hom.op φ) x₁,
            SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
              (Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0))).trans hθv
        · exact congrArg (fun φ => (D : SSet.{u}).map (Quiver.Hom.op φ) q)
            (Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0))
      exact (e _ hv rfl).symm)
  refine ⟨ι₀ ≫ K, (Subcomplex.unionProd.isPushout S D).hom_ext ?_ ?_⟩
  · rw [← ι₀_comp_assoc, hK, ← ι₀_comp_assoc, hH₁]
    ext d ⟨b, y⟩
    exact congrArg (σ.app d) (Prod.ext (e₀ d b) rfl)
  · rw [← ι₀_comp_assoc, hK, ← ι₀_comp_assoc, hH₂, hF₀]

end InfinityCat
