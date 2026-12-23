import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# Locality of maps with unique lifts from the first vertex along cones

Let `p : X ⟶ S` be a left fibration with unique lifts from the first vertex.  Sections of `p` over
a simplicial set with a vertex from which every vertex receives a chosen edge, coherently along
the edges, are the points over that vertex.  Restriction of the spaces of sections along a map
into it is an equivalence when every section over the source comes from exactly one such point.

## Main results

* `InfinityCat.IsDiscreteLeftFibration.isEquivalence_precomp`: bijective sections suffice.
* `InfinityCat.IsDiscreteLeftFibration.isEquivalence_precomp_of_cone`: the criterion for cones.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace InfinityCat.IsDiscreteLeftFibration

variable {X S K L : SSet.{u}} {p : X ⟶ S}

/-- A vertex of the slice of a product at a vertex of the second factor. -/
theorem lift_id_const_app_zero (x : K _⦋0⦌) (q : L _⦋0⦌) :
    (lift (𝟙 K) (SSet.const q)).app (op ⦋0⦌) x = (x, q) :=
  Prod.ext rfl ((congrArg (fun θ => L.map (Quiver.Hom.op θ) q)
    (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (Functor.map_id_apply L _ q))

/-- Maps over the base out of a product with a simplex are constant along the simplex. -/
theorem app_eq_app_vertex_zero (hp : IsDiscreteLeftFibration p) {n : ℕ} {b : K ⟶ S}
    {v : K ⊗ Δ[n] ⟶ X} (hv : v ≫ p = fst _ _ ≫ b) (x : K _⦋0⦌)
    (q : (Δ[n] : SSet.{u}) _⦋0⦌) :
    v.app _ (x, q) = v.app _ (x, stdSimplex.obj₀Equiv.symm 0) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective q
  let θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨![0, i], fun a a' h => by
    fin_cases a <;> fin_cases a' <;> simp_all⟩
  let z : (K ⊗ Δ[n] : SSet.{u}) _⦋1⦌ :=
    (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, stdSimplex.objEquiv.symm θ)
  have hz : ∀ j : Fin 2, vertexOf z j =
      (x, stdSimplex.obj₀Equiv.symm (![0, i] j)) := fun j => by
    refine Prod.ext ?_ ?_
    · change K.map _ (K.map _ x) = x
      rw [← Functor.map_comp_apply, ← op_comp,
        show SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ from
          Subsingleton.elim _ _, op_id, Functor.map_id_apply]
    · apply stdSimplex.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
  have h := hp.end_eq_start (f := v.app _ z) (v := b.app _ x) (by
    rw [← NatTrans.comp_app_apply, hv]
    exact NatTrans.naturality_apply b _ x)
  rw [vertexOf_app v z 1, vertexOf_app v z 0, hz, hz] at h
  exact h

/-- Restriction of spaces of sections is an equivalence when it is bijective on sections. -/
theorem isEquivalence_precomp (hp : IsDiscreteLeftFibration p) (hl : leftFibrations p)
    (j : L ⟶ K) (b : K ⟶ S) {c : L ⟶ S} (hc : j ≫ b = c)
    (hi : ∀ s s' : K ⟶ X, s ≫ p = b → s' ≫ p = b → j ≫ s = j ≫ s' → s = s')
    (hs : ∀ t : L ⟶ X, t ≫ p = c → ∃ s : K ⟶ X, s ≫ p = b ∧ j ≫ s = t) :
    IsEquivalence (mapOver.precomp j hc p) := by
  have := hl.kanComplex_mapOver b
  have := hl.kanComplex_mapOver c
  refine isEquivalence_of_trivialFibration _ fun n => ?_
  refine LeftLocalization.hasLiftingProperty_restr (S := S) (X := Over.mk c) (Y := Over.mk b)
    (Over.homMk j hc) (Over.mk p) _ fun u₀ v₀ hu₀ hv₀ huv₀ => ?_
  let u : K ⊗ (∂Δ[n] : SSet.{u}) ⟶ X := u₀
  let v : L ⊗ Δ[n] ⟶ X := v₀
  have hu : u ≫ p = fst _ _ ≫ b := hu₀
  have hv : v ≫ p = fst _ _ ≫ c := hv₀
  have huv : (j ▷ _) ≫ u = (L ◁ ∂Δ[n].ι) ≫ v := huv₀
  let t : L ⟶ X := lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ v
  have ht : t ≫ p = c := by rw [Category.assoc, hv, lift_fst_assoc, Category.id_comp]
  obtain ⟨s, hsb, hst⟩ := hs t ht
  have ht₀ : ∀ l : L _⦋0⦌, t.app _ l = v.app _ (l, stdSimplex.obj₀Equiv.symm 0) := fun l =>
    congrArg (v.app _) (lift_id_const_app_zero l _)
  refine ⟨fst _ _ ≫ s, ?_, ?_, ?_⟩
  · change (fst _ _ ≫ s) ≫ p = _
    rw [Category.assoc, hsb]
    rfl
  · change (K ◁ ∂Δ[n].ι) ≫ fst _ _ ≫ s = u
    rw [whiskerLeft_fst_assoc]
    refine hp.hom_ext (by rw [Category.assoc, hsb, hu]) fun ⟨x, q⟩ => ?_
    let uq : K ⟶ X := lift (𝟙 K) (SSet.const q) ≫ u
    have huq : uq = s := by
      refine hi _ _ (by rw [Category.assoc, hu, lift_fst_assoc, Category.id_comp]) hsb ?_
      refine hp.hom_ext (by simp only [uq, Category.assoc, hu, hsb, lift_fst_assoc,
        Category.id_comp]) fun l => ?_
      rw [hst, ht₀, ← app_eq_app_vertex_zero hp hv l q.1]
      have e := congrArg (fun φ => φ.app (op ⦋0⦌) (l, q)) huv
      exact (congrArg (u.app _) (lift_id_const_app_zero (j.app _ l) q)).trans e
    rw [← huq]
    exact congrArg (u.app _) (lift_id_const_app_zero x q)
  · change (j ▷ Δ[n]) ≫ fst _ _ ≫ s = v
    rw [whiskerRight_fst_assoc, hst]
    refine hp.hom_ext (by rw [Category.assoc, ht, hv]) fun ⟨l, q⟩ => ?_
    exact (ht₀ l).trans (app_eq_app_vertex_zero hp hv l q).symm

/-- Restriction of spaces of sections from a cone is an equivalence when every section over the
base of the cone comes from exactly one point over its tip.  Here the tip `z` has an edge `e x`
to every vertex `x`, and these form a triangle with every edge. -/
theorem isEquivalence_precomp_of_cone (hp : IsDiscreteLeftFibration p) (hl : leftFibrations p)
    (j : L ⟶ K) (b : K ⟶ S) {c : L ⟶ S} (hc : j ≫ b = c) (z : K _⦋0⦌) (e : K _⦋0⦌ → K _⦋1⦌)
    (he₀ : ∀ x, vertexOf (e x) (0 : Fin 2) = z)
    (he₁ : ∀ x, vertexOf (e x) (1 : Fin 2) = x)
    (htri : ∀ f : K _⦋1⦌, ∃ σ : K _⦋2⦌, K.δ 2 σ = e (vertexOf f (0 : Fin 2)) ∧
      K.δ 1 σ = e (vertexOf f (1 : Fin 2)) ∧ K.δ 0 σ = f)
    (h : ∀ t : L ⟶ X, t ≫ p = c → ∃! x : X _⦋0⦌, p.app _ x = b.app _ z ∧
      ∀ (l : L _⦋0⦌) (y : X _⦋1⦌), p.app _ y = b.app _ (e (j.app _ l)) →
        vertexOf y (0 : Fin 2) = x → vertexOf y (1 : Fin 2) = t.app _ l) :
    IsEquivalence (mapOver.precomp j hc p) := by
  have value : ∀ (s : K ⟶ X), s ≫ p = b → ∀ (x : K _⦋0⦌) (y : X _⦋1⦌),
      p.app _ y = b.app _ (e x) → vertexOf y (0 : Fin 2) = s.app _ z →
        vertexOf y (1 : Fin 2) = s.app _ x := fun s hs x y hy hy₀ => by
    have : y = s.app _ (e x) := hp.simplex_ext (n := ⦋1⦌)
      (by rw [hy, ← hs]; rfl) (by rw [hy₀, vertexOf_app, he₀])
    rw [this, vertexOf_app, he₁]
  refine isEquivalence_precomp hp hl j b hc (fun s s' hs hs' hss => ?_) (fun t ht => ?_)
  · have hcs : (j ≫ s) ≫ p = c := by rw [Category.assoc, hs, hc]
    have hz : s.app _ z = s'.app _ z := (h _ hcs).unique
      ⟨by rw [← NatTrans.comp_app_apply, hs],
        fun l y hy hy₀ => value s hs (j.app _ l) y hy hy₀⟩
      ⟨by rw [← NatTrans.comp_app_apply, hs'],
        fun l y hy hy₀ => by
          rw [hss]
          exact value s' hs' (j.app _ l) y hy hy₀⟩
    refine hp.hom_ext (hs.trans hs'.symm) fun x => ?_
    have hy : p.app _ (s.app _ (e x)) = b.app _ (e x) := by rw [← NatTrans.comp_app_apply, hs]
    have := value s' hs' x (s.app _ (e x)) hy (by rw [vertexOf_app, he₀, hz])
    rwa [vertexOf_app, he₁] at this
  · obtain ⟨x, ⟨hx, hx'⟩, -⟩ := h t ht
    have hlift : ∀ v : K _⦋0⦌, ∃ y : X _⦋1⦌, p.app _ y = b.app _ (e v) ∧
        vertexOf y (0 : Fin 2) = x := fun v =>
      (hp 1 (b.app _ (e v)) x (by rw [hx, vertexOf_app, he₀])).exists
    choose y hy hy₀ using hlift
    let a : K _⦋0⦌ → X _⦋0⦌ := fun v => vertexOf (y v) (1 : Fin 2)
    have ha : ∀ v, p.app _ (a v) = b.app _ v := fun v => by
      rw [← vertexOf_app, hy, vertexOf_app, he₁]
    have hE : ∀ f : K _⦋1⦌, vertexOf (hp.liftSimplex b a ha f) 1 =
        a (vertexOf f 1) := fun f => by
      obtain ⟨σ, h₂, h₁, h₀⟩ := htri f
      obtain ⟨τ, ⟨hτ, hτ₀⟩, -⟩ := hp 2 (b.app _ σ) x (by
        rw [hx, vertexOf_app, ← he₀ (vertexOf f (0 : Fin 2)), ← h₂]
        exact congrArg (b.app _) (vertexOf_map (SimplexCategory.δ 2).op σ 0))
      have face : ∀ (i : Fin 3) (v : K _⦋0⦌), K.δ i σ = e v → i.succAbove (0 : Fin 2) = 0 →
          X.δ i τ = y v := fun i v hi hi0 => by
        refine hp.simplex_ext (n := ⦋1⦌) ?_ ?_
        · rw [hy, ← hi, δ_naturality_apply, δ_naturality_apply, hτ]
        · refine ((vertexOf_map (SimplexCategory.δ i).op τ 0).trans ?_).trans (hy₀ v).symm
          rw [show (SimplexCategory.δ i).op.unop.toOrderHom 0 = 0 from hi0, hτ₀]
      have hf : X.δ 0 τ = hp.liftSimplex b a ha f := by
        refine hp.simplex_ext (n := ⦋1⦌) ?_ ?_
        · rw [app_liftSimplex, δ_naturality_apply, hτ, ← δ_naturality_apply, h₀]
        · rw [start_liftSimplex]
          change _ = vertexOf (y _) (1 : Fin 2)
          rw [← face 2 _ h₂ rfl]
          exact (vertexOf_map (SimplexCategory.δ 0).op τ 0).trans
            (vertexOf_map (SimplexCategory.δ 2).op τ 1).symm
      change _ = vertexOf (y _) (1 : Fin 2)
      rw [← hf, ← face 1 _ h₁ rfl]
      exact (vertexOf_map (SimplexCategory.δ 0).op τ 1).trans
        (vertexOf_map (SimplexCategory.δ 1).op τ 1).symm
    refine ⟨hp.liftMap b a ha hE, hp.liftMap_comp b a ha hE, hp.hom_ext ?_ fun l => ?_⟩
    · rw [Category.assoc, hp.liftMap_comp, hc, ht]
    · change (hp.liftMap b a ha hE).app _ (j.app _ l) = _
      rw [hp.liftMap_app_vertex]
      exact hx' l _ (hy _) (hy₀ _)

end InfinityCat.IsDiscreteLeftFibration
