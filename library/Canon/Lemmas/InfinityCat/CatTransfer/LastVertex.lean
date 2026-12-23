import Canon.Lemmas.InfinityCat.CatColimits.InvertingMaps
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Lemmas.InfinityCat.FibrewiseTrivialFibration
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Inverting coCartesian edges over a simplex

The total space of a coCartesian fibration over a simplex retracts onto the fibre over the last
vertex, by a homotopy with coCartesian components, and the retraction makes coCartesian edges
invertible.  So restriction to that fibre is an equivalence from the space of maps that invert
the coCartesian edges (Lurie, *Higher topos theory*, Corollary 3.3.4.3, over a simplex).

## Main results

* `InfinityCat.CatTransfer.exists_retraction_of_contraction`: the retraction and the homotopy,
  over a quasicategory that contracts onto a vertex.
* `InfinityCat.CatTransfer.exists_retraction_last`: the case of the last vertex of a simplex.
* `InfinityCat.CatTransfer.isEquivalence_invertingRestrict_of_retraction`: restriction along the
  inclusion of such a retract is an equivalence.
* `InfinityCat.CatTransfer.isEquivalence_invertingRestrict_last`: the case of the last fibre.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry pre)
open SSet (yonedaEquiv)

namespace InfinityCat.CatTransfer

section Component

variable {X Y : SSet.{u}}

/-- The component of a homotopy at a vertex is its value at a degenerate edge and the edge of
the interval. -/
theorem component_eq (G : X ⊗ Δ[1] ⟶ Y) (k : X _⦋0⦌) :
    yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G) =
      G.app (op ⦋1⦌) (X.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) :=
  (SSet.yonedaEquiv_comp _ _).trans
    (congrArg (G.app (op ⦋1⦌)) (Prod.ext (yonedaEquiv_const_edge k) rfl))

/-- The value of a homotopy from the identity at a simplex and the start of the interval. -/
theorem app_const_zero {G : X ⊗ Δ[1] ⟶ X} (h₀ : ι₀ ≫ G = 𝟙 X) {d : SimplexCategoryᵒᵖ}
    (x : X.obj d) :
    G.app d (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0)) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) x

/-- The value of a homotopy at a simplex and the end of the interval. -/
theorem app_const_one (G : X ⊗ Δ[1] ⟶ Y) {d : SimplexCategoryᵒᵖ} (x : X.obj d) :
    G.app d (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) =
      (ι₁ ≫ G).app d x :=
  rfl

/-- The start of a homotopy at a vertex. -/
theorem app_vertex_zero (G : X ⊗ Δ[1] ⟶ Y) (k : X _⦋0⦌) :
    G.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0) = (ι₀ ≫ G).app _ k := by
  exact congrArg (G.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun a => by fin_cases a; rfl)))))

/-- The end of a homotopy at a vertex. -/
theorem app_vertex_one (G : X ⊗ Δ[1] ⟶ Y) (k : X _⦋0⦌) :
    G.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 1) = (ι₁ ≫ G).app _ k := by
  exact congrArg (G.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun a => by fin_cases a; rfl)))))

end Component

section LastFibre

variable {X S : SSet.{u}} {q : X ⟶ S}

/-- The last vertex of a simplex. -/
noncomputable abbrev lastVertex (n : ℕ) : (Δ[n] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm (Fin.last n)

/-- A coCartesian fibration over a quasicategory that contracts onto a vertex retracts onto the
fibre over it, by a homotopy with coCartesian components, and the retraction makes coCartesian
edges invertible. -/
theorem exists_retraction_of_contraction [Quasicategory S] (hq : IsCoCartesianFibration q)
    (s₀ : S _⦋0⦌) (H₀ : S ⊗ Δ[1] ⟶ S) (hH₀ : ι₀ ≫ H₀ = 𝟙 S) (hH₁ : ι₁ ≫ H₀ = SSet.const s₀)
    (hHs : lift (SSet.const s₀) (𝟙 (Δ[1] : SSet.{u})) ≫ H₀ = SSet.const s₀) :
    ∃ (r : X ⟶ (fibre q s₀ : SSet.{u})) (G : X ⊗ Δ[1] ⟶ X),
      (fibre q s₀).ι ≫ r = 𝟙 _ ∧ ι₀ ≫ G = 𝟙 X ∧
        ι₁ ≫ G = r ≫ (fibre q s₀).ι ∧
        (∀ (k : X _⦋0⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌),
          IsCoCartesianEdge q (G.app (op ⦋1⦌) (X.σ 0 k, t))) ∧
        ∀ e, IsCoCartesianEdge q e →
          (fibre q s₀ : SSet.{u}).IsInvertibleEdge (r.app _ e) := by
  have := hq.1
  have hdeg : ∀ x : X _⦋0⦌, IsCoCartesianEdge q (X.σ 0 x) := fun x =>
    isCoCartesianEdge_of_isInvertibleEdge hq.1 (Edge.id x) ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩
  let A := fibre q s₀
  let H : X ⊗ Δ[1] ⟶ S := q ▷ Δ[1] ≫ H₀
  obtain ⟨G, hGq, hGA, hG₀, hGc⟩ := hq.exists_coCartesian_homotopy_of_mono A.ι (𝟙 X) H
    (fst _ _ ≫ A.ι)
    (by rw [Category.id_comp, ι₀_comp_assoc, hH₀, Category.comp_id])
    (by
      rw [Category.assoc, fibre_ι_comp, comp_const, ← comp_whiskerRight_assoc, fibre_ι_comp]
      have h : (SSet.const s₀ : (A : SSet.{u}) ⟶ S) ▷ (Δ[1] : SSet.{u}) =
          snd _ _ ≫ lift (SSet.const s₀) (𝟙 _) := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [whiskerRight_fst, Category.assoc, lift_fst, comp_const, comp_const]
        · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
      rw [h, Category.assoc, hHs, comp_const])
    (by rw [Category.comp_id, ← Category.assoc, ι₀_fst, Category.id_comp])
    (fun k => by
      rw [lift_fst_assoc, const_comp, yonedaEquiv_const_edge]
      exact hdeg _)
  have h₁ : (ι₁ ≫ G) ≫ q = SSet.const s₀ := by
    rw [Category.assoc, hGq, ι₁_comp_assoc, hH₁, comp_const]
  let r : X ⟶ (A : SSet.{u}) := Subcomplex.lift _ (range_le_fibre q _ _ h₁)
  have hr : r ≫ A.ι = ι₁ ≫ G := Subcomplex.lift_ι _ _
  have hcomp : ∀ k, IsCoCartesianEdge q
      (G.app (op ⦋1⦌) (X.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) := fun k =>
    component_eq G k ▸ hGc k
  refine ⟨r, G, ?_, hG₀, hr.symm, fun k t => ?_, fun e he => ?_⟩
  · refine (cancel_mono A.ι).1 ?_
    rw [Category.assoc, hr, Category.id_comp]
    calc A.ι ≫ ι₁ ≫ G = ι₁ ≫ (A.ι ▷ Δ[1] ≫ G) := (ι₁_comp_assoc A.ι G).symm
      _ = A.ι := by rw [hGA, ← Category.assoc, ι₁_fst, Category.id_comp]
  · obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    have hφ : ∀ ψ : ⦋1⦌ ⟶ ⦋1⦌, ψ = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 ∨ ψ = 𝟙 _ ∨
        ψ = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := fun ψ => by
      have h₀ : ψ.toOrderHom 0 ≤ ψ.toOrderHom 1 := ψ.toOrderHom.monotone (by decide)
      rcases Fin.exists_fin_two.1 ⟨_, (rfl : ψ.toOrderHom 0 = _)⟩ with a | a <;>
        rcases Fin.exists_fin_two.1 ⟨_, (rfl : ψ.toOrderHom 1 = _)⟩ with b | b <;>
          rw [a, b] at h₀
      · exact .inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
          fin_cases j <;> assumption)))
      · exact .inr (.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
          fin_cases j <;> assumption))))
      · exact absurd h₀ (by decide)
      · exact .inr (.inr (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
          fin_cases j <;> assumption))))
    rcases hφ φ with rfl | rfl | rfl
    · rw [app_const_zero hG₀]
      exact hdeg k
    · exact hcomp k
    · rw [app_const_one, σ_naturality_apply]
      exact hdeg _
  · let s : (Δ[1] : SSet.{u}) _⦋1⦌ := yonedaEquiv (𝟙 _)
    let t₁ : X _⦋2⦌ := G.app _ (X.σ 1 e, (Δ[1] : SSet.{u}).σ 0 s)
    let t₂ : X _⦋2⦌ := G.app _ (X.σ 0 e, (Δ[1] : SSet.{u}).σ 1 s)
    have δG : ∀ (i : Fin 3) (x : X _⦋2⦌) (z : (Δ[1] : SSet.{u}) _⦋2⦌),
        X.δ i (G.app _ (x, z)) = G.app _ (X.δ i x, (Δ[1] : SSet.{u}).δ i z) := fun i x z =>
      (δ_naturality_apply G i (x, z)).symm
    -- the square of a coCartesian edge and the components at its ends
    have s₂ : (Δ[1] : SSet.{u}).δ (2 : Fin 3) ((Δ[1] : SSet.{u}).σ 0 s) =
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) :=
      stdSimplex.objEquiv.injective (by decide)
    have s₀ : (Δ[1] : SSet.{u}).δ (0 : Fin 3) ((Δ[1] : SSet.{u}).σ 1 s) =
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) :=
      stdSimplex.objEquiv.injective (by decide)
    have hd : IsCoCartesianEdge q (G.app _ (e, s)) := by
      have h := IsCoCartesianEdge.long_of_triangle hq.1 t₁
      rw [δG, δG, δG, show X.δ (2 : Fin 3) (X.σ 1 e) = e from X.δ_comp_σ_succ_apply (1 : Fin 2) e,
        show X.δ (1 : Fin 3) (X.σ 1 e) = e from X.δ_comp_σ_self_apply (1 : Fin 2) e,
        show X.δ (0 : Fin 3) (X.σ 1 e) = X.σ 0 (X.δ 0 e) from
          X.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) e,
        show (Δ[1] : SSet.{u}).δ (1 : Fin 3) ((Δ[1] : SSet.{u}).σ 0 s) = s from
          (Δ[1] : SSet.{u}).δ_comp_σ_succ_apply (0 : Fin 2) s,
        show (Δ[1] : SSet.{u}).δ (0 : Fin 3) ((Δ[1] : SSet.{u}).σ 0 s) = s from
          (Δ[1] : SSet.{u}).δ_comp_σ_self_apply (0 : Fin 2) s, s₂, app_const_zero hG₀] at h
      exact h he (hcomp _)
    have hre : IsCoCartesianEdge q (A.ι.app _ (r.app _ e)) := by
      have h := IsCoCartesianEdge.second_of_triangle hq.1 t₂
      rw [δG, δG, δG, show X.δ (2 : Fin 3) (X.σ 0 e) = X.σ 0 (X.δ 1 e) from
          X.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e,
        show X.δ (1 : Fin 3) (X.σ 0 e) = e from X.δ_comp_σ_succ_apply (0 : Fin 2) e,
        show X.δ (0 : Fin 3) (X.σ 0 e) = e from X.δ_comp_σ_self_apply (0 : Fin 2) e,
        show (Δ[1] : SSet.{u}).δ (2 : Fin 3) ((Δ[1] : SSet.{u}).σ 1 s) = s from
          (Δ[1] : SSet.{u}).δ_comp_σ_succ_apply (1 : Fin 2) s,
        show (Δ[1] : SSet.{u}).δ (1 : Fin 3) ((Δ[1] : SSet.{u}).σ 1 s) = s from
          (Δ[1] : SSet.{u}).δ_comp_σ_self_apply (1 : Fin 2) s, s₀, app_const_one,
        show (ι₁ ≫ G).app _ e = A.ι.app _ (r.app _ e) from
          (ConcreteCategory.congr_hom (NatTrans.congr_app hr _) e).symm] at h
      exact h (hcomp _) hd
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (Edge.mk' (r.app _ e)) hre
    exact ⟨I⟩

/-- The retraction of a coCartesian fibration over a simplex onto the fibre over the last vertex,
with its homotopy: the components are coCartesian and coCartesian edges become invertible. -/
theorem exists_retraction_last {n : ℕ} {q : X ⟶ Δ[n]} (hq : IsCoCartesianFibration q) :
    ∃ (r : X ⟶ (fibre q (lastVertex n) : SSet.{u})) (G : X ⊗ Δ[1] ⟶ X),
      (fibre q (lastVertex n)).ι ≫ r = 𝟙 _ ∧ ι₀ ≫ G = 𝟙 X ∧
        ι₁ ≫ G = r ≫ (fibre q (lastVertex n)).ι ∧
        (∀ (k : X _⦋0⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌),
          IsCoCartesianEdge q (G.app (op ⦋1⦌) (X.σ 0 k, t))) ∧
        ∀ e, IsCoCartesianEdge q e →
          (fibre q (lastVertex n) : SSet.{u}).IsInvertibleEdge (r.app _ e) :=
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} n
  exists_retraction_of_contraction hq _ (simplexToLast n) (ι₀_simplexToLast n) (ι₁_simplexToLast n)
    (lift_last_simplexToLast n)

end LastFibre

section Retract

variable {A X T : SSet.{u}} [Quasicategory T] {S : X _⦋1⦌ → Prop} {S' : A _⦋1⦌ → Prop}

omit [Quasicategory T] in
/-- A vertex of maps gives invertible values at invertible edges. -/
theorem isInvertibleEdge_app_vertex (f : ((ihom A).obj T) _⦋0⦌) {c : A _⦋1⦌}
    (hc : A.IsInvertibleEdge c) :
    T.IsInvertibleEdge (f.app _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c) := by
  refine cast (congrArg _ ?_) (LocalizationExistence.isInvertibleEdge_app
    (lift (𝟙 A) (SSet.const f) ≫ (ihom.ev A).app T) hc)
  exact congrArg (fun θ => f.app _ θ c) (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))

/-- A homotopy with values in a class gives one of the maps that invert the class. -/
theorem exists_homotopy_invertingMaps (G : X ⊗ Δ[1] ⟶ X) {r : X ⟶ X} (hG₀ : ι₀ ≫ G = 𝟙 X)
    (hG₁ : ι₁ ≫ G = r) (hr : ∀ c, S c → X.IsInvertibleEdge (r.app _ c))
    (hG : ∀ (k : X _⦋0⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌),
      S (G.app _ (X.σ 0 k, t))) :
    ∃ Ψ : (invertingMaps S T : SSet.{u}) ⊗ Δ[1] ⟶ (invertingMaps S T : SSet.{u}),
      ι₀ ≫ Ψ = 𝟙 _ ∧
        ι₁ ≫ Ψ ≫ (invertingMaps S T).ι = (invertingMaps S T).ι ≫ (pre r).app T := by
  let K := invertingMaps S T
  let M : X ⊗ ((K : SSet.{u}) ⊗ Δ[1]) ⟶ X ⊗ (ihom X).obj T :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ G) (snd _ _ ≫ fst _ _ ≫ K.ι)
  let Φ : (K : SSet.{u}) ⊗ Δ[1] ⟶ (ihom X).obj T := curry (M ≫ (ihom.ev X).app T)
  have hΦ₀ : ι₀ ≫ Φ = K.ι := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_eq, ← Category.assoc]
    refine congrArg (· ≫ (ihom.ev X).app T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc,
        ι₀_snd, comp_const, whiskerLeft_fst]
      refine Eq.trans ?_ ((congrArg (fst X (K : SSet.{u}) ≫ ·) hG₀).trans (Category.comp_id _))
      rw [← Category.assoc]
      congr 1
    · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, ι₀_fst_assoc, whiskerLeft_snd]
  have hΦ₁ : ι₁ ≫ Φ = K.ι ≫ (pre r).app T := by
    apply MonoidalClosed.uncurry_injective
    refine (MonoidalClosed.uncurry_natural_left _ _).trans ?_
    refine Eq.trans ?_ (MonoidalClosed.uncurry_natural_left _ _).symm
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre, whisker_exchange_assoc]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ (ihom.ev X).app T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc,
        ι₁_snd, comp_const, Category.assoc, whiskerLeft_fst, whiskerRight_fst, ← hG₁]
      rw [← Category.assoc (fst _ _)]
      congr 1
    · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, ι₁_fst_assoc, Category.assoc,
        whiskerLeft_snd, whiskerRight_snd_assoc]
  -- the edges of the homotopy are invertible
  have hedge : ∀ z : ((K : SSet.{u}) ⊗ Δ[1]) _⦋1⦌, ((ihom X).obj T).IsInvertibleEdge (Φ.app _ z) :=
    fun z => isInvertibleEdge_of_components (Edge.mk' (Φ.app _ z)) fun a => by
      refine cast (congrArg _ ?_)
        (isInvertibleEdge_app_of_mem_invertingMaps z.1.2 (𝟙 _) _ (hG a z.2))
      have hc : (SSet.const a : (ihom X).obj T ⟶ X).app (op ⦋1⦌) (Φ.app _ z) = X.σ 0 a :=
        congrArg (fun φ => X.map φ a) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
      have hM : uncurry Φ = M ≫ (ihom.ev X).app T := MonoidalClosed.uncurry_curry _
      rw [MonoidalClosed.uncurry_eq] at hM
      refine Eq.trans ?_
        (congrArg (fun x => ((ihom.ev X).app T).app (op ⦋1⦌) (x, Φ.app _ z)) hc).symm
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hM (op ⦋1⦌))
        ((X.σ 0 a, z) : (X ⊗ ((K : SSet.{u}) ⊗ Δ[1])).obj (op ⦋1⦌))).symm
  have hcore : ∀ {d : SimplexCategoryᵒᵖ} (z : ((K : SSet.{u}) ⊗ Δ[1]).obj d),
      Φ.app d z ∈ (core ((ihom X).obj T)).obj d := fun z e =>
    (isInvertibleEdge_iff_edge _).2 (NatTrans.naturality_apply Φ e.op z ▸ hedge _)
  have hend : ∀ (k : (K : SSet.{u}) _⦋0⦌) (j : Fin 2),
      Φ.app _ (k, stdSimplex.obj₀Equiv.symm j) ∈ invertingVertices S T := fun k => by
    refine Fin.forall_fin_two.2 ⟨?_, fun c hc => ?_⟩
    · rw [app_vertex_zero, hΦ₀]
      have hk := k.2.2 (𝟙 _)
      rw [op_id, Functor.map_id_apply] at hk
      exact hk
    · rw [app_vertex_one, hΦ₁]
      refine cast (congrArg _ ?_) (isInvertibleEdge_app_vertex k.1 (hr c hc))
      exact (pre_app_app r k.1 _ c).symm
  have hrange : Subcomplex.range Φ ≤ K := by
    rintro d _ ⟨z, rfl⟩
    refine ⟨hcore z, fun v => ?_⟩
    rw [← NatTrans.naturality_apply]
    have h := hend (((K : SSet.{u}) ⊗ Δ[1]).map v.op z).1
      (stdSimplex.obj₀Equiv (((K : SSet.{u}) ⊗ Δ[1]).map v.op z).2)
    rw [Equiv.symm_apply_apply] at h
    exact h
  refine ⟨Subcomplex.lift Φ hrange, ?_, ?_⟩
  · rw [← cancel_mono K.ι, Category.assoc, Subcomplex.lift_ι, hΦ₀, Category.id_comp]
  · rw [Subcomplex.lift_ι, hΦ₁]

/-- Restriction of maps that invert a class of edges along the inclusion of a retract is an
equivalence, when the retraction makes the class invertible and is joined to the identity by a
homotopy with values in the class. -/
theorem isEquivalence_invertingRestrict_of_retraction
    [KanComplex (invertingMaps S T : SSet.{u})] [KanComplex (invertingMaps S' T : SSet.{u})]
    (i : A ⟶ X) (hi : ∀ c, S' c → S (i.app _ c)) (r : X ⟶ A) (hir : i ≫ r = 𝟙 A)
    (hr : ∀ c, S c → A.IsInvertibleEdge (r.app _ c))
    (G : X ⊗ Δ[1] ⟶ X) (hG₀ : ι₀ ≫ G = 𝟙 X) (hG₁ : ι₁ ≫ G = r ≫ i)
    (hG : ∀ (k : X _⦋0⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌), S (G.app _ (X.σ 0 k, t))) :
    IsEquivalence (invertingRestrict (T := T) i hi) := by
  let K := invertingMaps S T
  let K' := invertingMaps S' T
  have hback : Subcomplex.range (K'.ι ≫ (pre r).app T) ≤ K := by
    rintro d _ ⟨f, rfl⟩
    refine ⟨((coreMap ((pre r).app T)).app d ⟨f.1, f.2.1⟩).2, fun v c hc => ?_⟩
    exact cast (congrArg _ (pre_app_app r f.1 _ c).symm)
      (isInvertibleEdge_app_vertex (((ihom A).obj T).map v.op f.1) (hr c hc))
  let back : (K' : SSet.{u}) ⟶ (K : SSet.{u}) := Subcomplex.lift _ hback
  obtain ⟨Ψ, hΨ₀, hΨ₁⟩ := exists_homotopy_invertingMaps (S := S) (T := T) G hG₀ hG₁
    (fun c hc => LocalizationExistence.isInvertibleEdge_app i (hr c hc)) hG
  refine ⟨inferInstance, inferInstance, back, ⟨Ψ, hΨ₀, ?_, fun k => ?_⟩, ?_⟩
  · refine (cancel_mono K.ι).1 ?_
    calc (ι₁ ≫ Ψ) ≫ K.ι = K.ι ≫ (pre (r ≫ i)).app T := (Category.assoc _ _ _).trans hΨ₁
      _ = (K.ι ≫ (pre i).app T) ≫ (pre r).app T := by
        rw [MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc]
      _ = (invertingRestrict i hi ≫ back) ≫ K.ι := rfl
  · obtain ⟨I⟩ := SSet.nonempty_invStruct_of_kanComplex
      (Edge.mk' (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ Ψ)))
    exact (isInvertibleEdge_iff_edge _).2 ⟨I⟩
  · have h : back ≫ invertingRestrict i hi = 𝟙 _ := by
      refine (cancel_mono K'.ι).1 ?_
      calc (back ≫ invertingRestrict i hi) ≫ K'.ι
          = (K'.ι ≫ (pre r).app T) ≫ (pre i).app T := rfl
        _ = K'.ι ≫ (pre (i ≫ r)).app T := by
          rw [MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc]
        _ = 𝟙 _ ≫ K'.ι := by
          rw [hir, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
    exact h ▸ areNaturallyEquivalent_refl _

end Retract

/-- Restriction to the fibre over the last vertex is an equivalence from the maps that invert
the coCartesian edges of a coCartesian fibration over a simplex. -/
theorem isEquivalence_invertingRestrict_last {X T : SSet.{u}} [Quasicategory T] {n : ℕ}
    {q : X ⟶ Δ[n]} (hq : IsCoCartesianFibration q) {S : X _⦋1⦌ → Prop}
    (hS : ∀ c, S c ↔ IsCoCartesianEdge q c)
    {S' : (fibre q (lastVertex n) : SSet.{u}) _⦋1⦌ → Prop}
    (hi : ∀ c, S' c → S ((fibre q (lastVertex n)).ι.app _ c))
    [KanComplex (invertingMaps S T : SSet.{u})] [KanComplex (invertingMaps S' T : SSet.{u})] :
    IsEquivalence (invertingRestrict (T := T) (fibre q (lastVertex n)).ι hi) := by
  obtain ⟨r, G, hir, hG₀, hG₁, hG, hr⟩ := exists_retraction_last hq
  exact isEquivalence_invertingRestrict_of_retraction _ hi r hir (fun c hc => hr c ((hS c).1 hc))
    G hG₀ hG₁ fun k t => (hS _).2 (hG k t)

end InfinityCat.CatTransfer
