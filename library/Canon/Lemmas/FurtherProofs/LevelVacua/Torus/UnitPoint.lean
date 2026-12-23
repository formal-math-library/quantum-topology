/-
A point with the label of the unit, glued in at any leg of a sphere with three points.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Annulus
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.ThreeSphere

/-!
# Points of the unit

A sphere with three points gets one point more when another sphere with three points, one of them
with the label of the unit, is glued in at one of its legs.  The vectors which arise depend neither
on the leg nor on the order of the two spheres, up to factors of the three labels: when the point of
the unit is capped with a disc, the sphere glued in is an annulus, which does nothing.

## Main definitions and results

* `LevelVacua.IsCapped`: a vector which is the image of another once one point is capped.
* `LevelVacua.exists_map_eq_smul_map`: diffeomorphisms of a sphere with three points.
* `LevelVacua.exists_pairEmbedding_swap_eq_smul`: the point of the unit comes before or after.
* `LevelVacua.exists_pairEmbedding_right_eq_smul`: the point of the unit comes after both times.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface Set
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped TensorProduct

namespace LevelVacua

variable {Λ : Type} [LabelSet Λ] [Finite Λ]

/-- **Two diffeomorphisms of a sphere with three points** which agree there differ by factors of the
three labels. -/
theorem exists_map_eq_smul_map (V : BordismB.ModularFunctor Λ) {Y Z : MarkedSurface}
    (hY : IsSphere Y) (hZ : IsSphere Z) (y : Fin 3 ≃ Y.points) {φ φ' : Morphism.MarkedDiffeo Y Z}
    (h : ∀ k, φ.1 (y k) = φ'.1 (y k)) :
    ∃ t : Fin 3 → Λ → ℂ, (∀ k v, t k v ≠ 0) ∧ ∀ (l : Fin 3 → Λ) (m : Z.points → Λ)
      (g g' : Labeled.mk Y (l ∘ y.symm) ⟶ Labeled.mk Z m), g.toMorphism = ⟨Quot.mk _ φ, 0⟩ →
        g'.toMorphism = ⟨Quot.mk _ φ', 0⟩ → ∀ u, V.map g u = (∏ k, t k (l k)) • V.map g' u := by
  have := hY.1
  obtain ⟨f, hf⟩ := exists_markedDiffeo_standardSphere hY.2 3 y
  have hS := isSphere_markedSphere (standardPoints 3) (standardRay 3)
  let d : Morphism.MarkedDiffeo Y Y := φ.trans (symmDiffeo φ')
  have hd (x : Y.points) : d.1 x = x := by
    obtain ⟨k, rfl⟩ := y.surjective x
    exact (congrArg φ'.1.symm (h k)).trans (φ'.1.symm_apply_apply _)
  let ψ : Morphism.MarkedDiffeo (standardSphere 3) (standardSphere 3) :=
    ((symmDiffeo f).trans d).trans f
  have hψ (x : (standardSphere 3).points) : ψ.1 x = x := by
    obtain ⟨z, rfl⟩ := (markedEquiv f).surjective x
    exact (congrArg (f.1 ∘ d.1) (f.1.symm_apply_apply _)).trans (congrArg f.1 (hd z))
  obtain ⟨t, ht, hV⟩ := exists_map_threeSphere V ψ hψ
  refine ⟨t, ht, fun l m g g' hg hg' u => ?_⟩
  have hde : fixHom d hd (l ∘ y.symm) ≫ pushHom f _ 0 = pushHom f _ 0 ≫ fixHom ψ hψ _ := by
    refine Labeled.Hom.ext ((comp_toMorphism (φ := d) (ψ := f) hS rfl rfl).trans
      (Eq.trans ?_ (comp_toMorphism (φ := f) (ψ := ψ) hS rfl rfl).symm))
    exact Morphism.ext (congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun x =>
      (congrArg (f.1 ∘ d.1) (f.1.symm_apply_apply x)).symm))) rfl
  have hgg : g = fixHom d hd (l ∘ y.symm) ≫ g' := by
    refine Labeled.Hom.ext (hg.trans (Eq.trans ?_
      (comp_toMorphism (φ := d) hZ (fixHom_toMorphism d hd _) hg').symm))
    exact Morphism.ext (congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun x =>
      (φ'.1.apply_symm_apply _).symm))) rfl
  have he : V.map (fixHom d hd (l ∘ y.symm)) u = (∏ k, t k (l k)) • u := by
    refine (bijective_map V (pushHom f _ 0)).injective ?_
    refine (map_comp_apply V _ _ u).symm.trans ((congrArg (fun k => V.map k u) hde).trans
      ((map_comp_apply V _ _ u).trans ((hV _ _).trans (Eq.trans ?_
        ((V.map (pushHom f _ 0)).hom.hom.map_smul _ u).symm))))
    have hl (k : Fin 3) : pushLabel f (l ∘ y.symm) (standardNumbering 3 k) = l k :=
      (congrArg (pushLabel f (l ∘ y.symm)) (Subtype.ext (hf k).symm)).trans
        ((pushLabel_apply f _ (y k)).trans (congrArg l (y.symm_apply_apply k)))
    simp only [hl]
    rfl
  rw [hgg, map_comp_apply, he]
  exact (V.map g').hom.hom.map_smul _ u

/-- The space of a disc with the label of the unit is not zero. -/
theorem exists_disc_ne_zero (V : BordismB.ModularFunctor Λ) :
    ∃ d : V.obj (Labeled.mk (standardSphere 1) fun _ => LabelSet.one), d ≠ 0 :=
  have : Nontrivial (V.obj (Labeled.mk (standardSphere 1) fun _ => LabelSet.one)) :=
    Module.nontrivial_of_finrank_eq_succ (R := ℂ)
      ((finrank_disc (V := V) fun _ => LabelSet.one).1 rfl)
  exists_ne 0

section Capped

variable {V : BordismB.ModularFunctor Λ} {W Y Z : MarkedSurface} {q : W.points} {e : _}

/-- The vector `x` of a surface becomes the image of `u` under the diffeomorphism `φ` once the point
`q` is capped with the vector `d` of a disc. -/
def IsCapped (d : V.obj (Labeled.mk (standardSphere 1) fun _ => LabelSet.one))
    (C : ((standardSphere 1).union W).Glueing (sumInl _ _ (standardNumbering 1 0)) (sumInr _ _ q) e
      Z) (φ : Morphism.MarkedDiffeo Y Z) {l : Y.points → Λ} {m : W.points → Λ}
    (u : V.obj (Labeled.mk Y l)) (x : V.obj (Labeled.mk W m)) : Prop :=
  ∃ (m' : Z.points → Λ) (h : IsPairLabelling (A := Labeled.mk (standardSphere 1) fun _ =>
      LabelSet.one) (B := Labeled.mk W m) (Z := Labeled.mk Z m') C)
    (g : Labeled.mk Y l ⟶ Labeled.mk Z m'), g.toMorphism = ⟨Quot.mk _ φ, 0⟩ ∧
      pairEmbedding V h (d ⊗ₜ x) = V.map g u

variable {Z' : MarkedSurface} {y : Fin 3 ≃ Y.points} {w : Option (Fin 3) ≃ W.points}

/-- **Capped vectors** which come from one vector of a sphere with three points differ by factors of
the three labels. -/
theorem exists_eq_smul_of_isCapped (hY : IsSphere Y) (hZ' : IsSphere Z')
    {d : V.obj (Labeled.mk (standardSphere 1) fun _ => LabelSet.one)} (hd : d ≠ 0)
    {e : _} {C : ((standardSphere 1).union W).Glueing (sumInl _ _ (standardNumbering 1 0))
      (sumInr _ _ (w none)) e Z}
    {e' : _} {C' : ((standardSphere 1).union W).Glueing (sumInl _ _ (standardNumbering 1 0))
      (sumInr _ _ (w none)) e' Z'}
    {φ : Morphism.MarkedDiffeo Y Z} {φ' : Morphism.MarkedDiffeo Y Z'}
    (hφ : ∀ k, C.collapse (φ.1 (y k)) = Sum.inr (w (some k)).1)
    (hφ' : ∀ k, C'.collapse (φ'.1 (y k)) = Sum.inr (w (some k)).1) {κ κ' : Λ → ℂ}
    (hκ : ∀ v, κ v ≠ 0) (hκ' : ∀ v, κ' v ≠ 0) (i j : Fin 3) :
    ∃ t : Fin 3 → Λ → ℂ, (∀ k v, t k v ≠ 0) ∧ ∀ (l : Fin 3 → Λ) (m : W.points → Λ)
      (u : V.obj (Labeled.mk Y (l ∘ y.symm))) (x x' : V.obj (Labeled.mk W m)),
      IsCapped d C φ u (κ (l i) • x) → IsCapped d C' φ' u (κ' (l j) • x') →
        x = (∏ k, t k (l k)) • x' := by
  obtain ⟨K, hK⟩ := exists_isGluedMorphism C C' ((idDiffeo (standardSphere 1)).sum (idDiffeo W))
    rfl rfl
  have hKφ (k : Fin 3) : (φ.trans K).1 (y k) = φ'.1 (y k) := by
    have hz := (φ.2.apply_mem_points_iff _).2 (y k).2
    refine C'.bijOn_collapse.injOn ((C'.mem_points_iff _).1 ((K.2.apply_mem_points_iff _).2 hz)).1
      ((C'.mem_points_iff _).1 ((φ'.2.apply_mem_points_iff _).2 (y k).2)).1
      ((collapse_apply_of_isGluedMorphism hK ⟨_, hz⟩).trans (Eq.trans ?_ (hφ' k).symm))
    exact congrArg ((idDiffeo (standardSphere 1)).sum (idDiffeo W)).1 (hφ k)
  obtain ⟨t, ht, hV⟩ := exists_map_eq_smul_map V hY hZ' y hKφ
  refine ⟨fun k v => t k v * ((if k = i then (κ v)⁻¹ else 1) * if k = j then κ' v else 1),
    fun k v => mul_ne_zero (ht k v) (mul_ne_zero ?_ ?_), ?_⟩
  · split_ifs
    exacts [inv_ne_zero (hκ v), one_ne_zero]
  · split_ifs
    exacts [hκ' v, one_ne_zero]
  rintro l m u x x' ⟨m₁, h₁, g₁, hg₁, hx⟩ ⟨m₂, h₂, g₂, hg₂, hx'⟩
  obtain ⟨K', hK', hKn⟩ := exists_hom_of_isGluedMorphism V h₁ h₂ hK (f := 𝟙 _) (g := 𝟙 _) rfl rfl
    rfl
  have h3 := hKn (d ⊗ₜ (κ (l i) • x))
  rw [hx, ← map_comp_apply, hV l m₂ (g₁ ≫ K') g₂ (comp_toMorphism hZ' hg₁ hK') hg₂ u, ← hx',
    TensorProduct.map_tmul, V.map_id, V.map_id] at h3
  have h4 : κ (l i) • x = (∏ k, t k (l k)) • κ' (l j) • x' := by
    refine sub_eq_zero.1 (of_not_not fun h => SatakeTheory.tmul_ne_zero (k := ℂ) hd h ?_)
    have h5 : (∏ k, t k (l k)) • (d ⊗ₜ[ℂ] (κ' (l j) • x')) = d ⊗ₜ (κ (l i) • x) :=
      (pairComponent_pairEmbedding h₂ _).symm.trans ((congrArg (pairComponent V h₂)
        (((pairEmbedding V h₂).map_smul _ _).trans h3)).trans (pairComponent_pairEmbedding h₂ _))
    rw [TensorProduct.tmul_sub, TensorProduct.tmul_smul (∏ k, t k (l k)), h5, sub_self]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq',
    if_pos (Finset.mem_univ i), if_pos (Finset.mem_univ j), ← inv_smul_smul₀ (hκ (l i)) x, h4,
    smul_smul, smul_smul, mul_left_comm, mul_assoc]

omit [Finite Λ] in
/-- The surface of a sphere with three points, one of which is capped, is an annulus. -/
theorem exists_capped_annulus {A : MarkedSurface} (hA : IsSphere A) (a : Fin 3 ≃ A.points) :
    ∃ (N : MarkedSurface) (c : _) (G : ((standardSphere 1).union A).Glueing
        (sumInl _ _ (standardNumbering 1 0)) (sumInr _ _ (a 1)) c N) (o p : N.points)
      (lN : Λ → N.points → Λ), IsSphere N ∧ o ≠ p ∧ (∀ z, z = o ∨ z = p) ∧
        G.collapse o = Sum.inr (a 0).1 ∧ G.collapse p = Sum.inr (a 2).1 ∧ (∀ v, lN v o = v) ∧
        (∀ v, lN v p = LabelSet.dual v) ∧
        ∀ v, IsPairLabelling (A := Labeled.mk (standardSphere 1) fun _ => LabelSet.one)
          (B := Labeled.mk A (![v, LabelSet.one, LabelSet.dual v] ∘ a.symm))
          (Z := Labeled.mk N (lN v)) G := by
  obtain ⟨N, c, G, hN⟩ := exists_glueing_union_isSphere
    (isSphere_markedSphere (standardPoints 1) (standardRay 1)) hA (standardNumbering 1 0) (a 1)
  have hinj : Function.Injective (sumInr (standardSphere 1) A) := fun x x' h =>
    Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))
  obtain ⟨e, he⟩ := exists_equiv_points G (s := fun i : Fin 2 => sumInr _ _ (a (![0, 2] i)))
    (hinj.comp (a.injective.comp (by decide))) fun x => by
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨fun h => Sum.inr_ne_inl (congrArg Subtype.val h), fun h =>
          absurd (a.injective (hinj h)) (by fin_cases i <;> decide)⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨z | z, rfl⟩ := (bijective_sumElim _ _).surjective x
        · obtain ⟨i, rfl⟩ := (standardNumbering 1).surjective z
          obtain rfl : i = 0 := Subsingleton.elim i 0
          exact absurd rfl h1
        · obtain ⟨k, rfl⟩ := a.surjective z
          fin_cases k
          exacts [⟨0, rfl⟩, absurd rfl h2, ⟨1, rfl⟩]
  choose lN h using fun v : Λ => exists_isPairLabelling_of_glueing
    (A := Labeled.mk (standardSphere 1) fun _ => LabelSet.one)
    (B := Labeled.mk A (![v, LabelSet.one, LabelSet.dual v] ∘ a.symm)) G
    ((congrArg ![v, LabelSet.one, LabelSet.dual v] (a.symm_apply_apply 1)).trans
      LabelSet.dual_one.symm)
  refine ⟨N, c, G, e 0, e 1, lN, hN, e.injective.ne (by decide), fun z => ?_, he 0, he 1,
    fun v => ((h v).label_eq _ (sumInr _ _ (a 0)) (he 0)).trans
      (congrArg ![v, LabelSet.one, LabelSet.dual v] (a.symm_apply_apply 0)),
    fun v => ((h v).label_eq _ (sumInr _ _ (a 2)) (he 1)).trans
      (congrArg ![v, LabelSet.one, LabelSet.dual v] (a.symm_apply_apply 2)), h⟩
  obtain ⟨i, rfl⟩ := e.surjective z
  fin_cases i
  exacts [.inl rfl, .inr rfl]

/-- **A point of the unit glued in before** a sphere with three points, when it is capped. -/
theorem exists_isCapped_left {A : MarkedSurface} (hA : IsSphere A) (hY : IsSphere Y)
    (a : Fin 3 ≃ A.points) {i : Fin 3} {c : _}
    {G : (A.union Y).Glueing (sumInl A Y (a 2)) (sumInr A Y (y i)) c W}
    (hG : ∀ k, G.collapse (w k) = k.elim (Sum.inl (a 1).1) fun k =>
      if k = i then Sum.inl (a 0).1 else Sum.inr (y k).1)
    {b : ∀ v, V.obj (Labeled.mk A (![v, LabelSet.one, LabelSet.dual v] ∘ a.symm))}
    (hb : ∀ v, b v ≠ 0) {d : V.obj (Labeled.mk (standardSphere 1) fun _ => LabelSet.one)}
    (hd : d ≠ 0) :
    ∃ (Z : MarkedSurface) (e : _) (C : ((standardSphere 1).union W).Glueing
        (sumInl _ _ (standardNumbering 1 0)) (sumInr _ _ (w none)) e Z)
      (φ : Morphism.MarkedDiffeo Y Z) (κ : Λ → ℂ), IsSphere Z ∧ (∀ v, κ v ≠ 0) ∧
        (∀ k, C.collapse (φ.1 (y k)) = Sum.inr (w (some k)).1) ∧
        ∀ (l : Fin 3 → Λ) (m : W.points → Λ) (h : IsPairLabelling
          (A := Labeled.mk A (![l i, LabelSet.one, LabelSet.dual (l i)] ∘ a.symm))
          (B := Labeled.mk Y (l ∘ y.symm)) (Z := Labeled.mk W m) G)
          (u : V.obj (Labeled.mk Y (l ∘ y.symm))),
          IsCapped d C φ u (κ (l i) • pairEmbedding V h (b (l i) ⊗ₜ u)) := by
  have hD := isSphere_markedSphere (standardPoints 1) (standardRay 1)
  obtain ⟨N, c₁, G₁, o, p, lN, hN, hop, hN2, hGo, hGp, ho, hp, h₁⟩ :=
    exists_capped_annulus (Λ := Λ) hA a
  have hn (v : Λ) := pairEmbedding_tmul_ne_zero (h₁ v) hd (hb v)
  obtain ⟨Z, c₂, d₁, C, H', hZ, hpts, hlab⟩ := exists_line (Λ := Λ) (a' := p) (j' := w none)
    hD hA hY (a.injective.ne (by decide)) G₁ G hGp (hG none)
  obtain ⟨φ, κ, hκ, hφi, hφ, hV⟩ := exists_annulus_left V hN hY hop hN2 H' ho hp hn
  refine ⟨Z, c₂, C, φ, fun v => (κ v)⁻¹, hZ, fun v => inv_ne_zero (hκ v), fun k => ?_,
    fun l m h u => ?_⟩
  · have hz := (φ.2.apply_mem_points_iff _).2 (y k).2
    refine eq_of_map_collapse_eq G ((C.mem_points_iff _).1 hz).2
      (Finset.inr_mem_disjSum.2 (w (some k)).2) ((hpts ⟨_, hz⟩).symm.trans
        (Eq.trans ?_ (congrArg Sum.inr (hG (some k))).symm))
    by_cases hk : k = i
    · subst hk
      exact ((congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.map G₁.collapse id) hφi).trans
        (congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.inl) hGo)).trans (congrArg Sum.inr (if_pos rfl).symm)
    · exact (congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.map G₁.collapse id)
        (hφ _ (y.injective.ne hk))).trans (congrArg Sum.inr (if_neg hk).symm)
  · obtain ⟨m', h', k', hz⟩ := hlab _ _ _ _ _ (h₁ (l i)) h
    obtain ⟨g, hg, hgu⟩ := hV _ m' (l i) k'
    refine ⟨m', h', g, hg, ?_⟩
    rw [TensorProduct.tmul_smul]
    refine ((pairEmbedding V h').map_smul _ _).trans ((congrArg _ ((pairEmbedding_line (hz V)
      (.inl ⟨injective_pairComponent_disc V (h₁ (l i)), injective_pairComponent_left V k' hN hop hN2
        ?_⟩) _ _ _).trans (hgu u))).trans (inv_smul_smul₀ (hκ (l i)) _))
    exact (ho _).trans ((LabelSet.dual_dual _).symm.trans (congrArg LabelSet.dual (hp _)).symm)

/-- **A point of the unit glued in after** a sphere with three points, when it is capped. -/
theorem exists_isCapped_right (hVU : HasSymmetricUnion V) {A : MarkedSurface} (hA : IsSphere A)
    (hY : IsSphere Y) (a : Fin 3 ≃ A.points) {i : Fin 3} {c : _}
    {G : (Y.union A).Glueing (sumInl Y A (y i)) (sumInr Y A (a 2)) c W}
    (hG : ∀ k, G.collapse (w k) = k.elim (Sum.inr (a 1).1) fun k =>
      if k = i then Sum.inr (a 0).1 else Sum.inl (y k).1)
    {b : ∀ v, V.obj (Labeled.mk A (![v, LabelSet.one, LabelSet.dual v] ∘ a.symm))}
    (hb : ∀ v, b v ≠ 0) {d : V.obj (Labeled.mk (standardSphere 1) fun _ => LabelSet.one)}
    (hd : d ≠ 0) :
    ∃ (Z : MarkedSurface) (e : _) (C : ((standardSphere 1).union W).Glueing
        (sumInl _ _ (standardNumbering 1 0)) (sumInr _ _ (w none)) e Z)
      (φ : Morphism.MarkedDiffeo Y Z) (κ : Λ → ℂ), IsSphere Z ∧ (∀ v, κ v ≠ 0) ∧
        (∀ k, C.collapse (φ.1 (y k)) = Sum.inr (w (some k)).1) ∧
        ∀ (l : Fin 3 → Λ) (m : W.points → Λ) (h : IsPairLabelling (A := Labeled.mk Y (l ∘ y.symm))
          (B := Labeled.mk A (![l i, LabelSet.one, LabelSet.dual (l i)] ∘ a.symm))
          (Z := Labeled.mk W m) G) (u : V.obj (Labeled.mk Y (l ∘ y.symm))),
          IsCapped d C φ u (κ (l i) • pairEmbedding V h (u ⊗ₜ b (l i))) := by
  have hD := isSphere_markedSphere (standardPoints 1) (standardRay 1)
  obtain ⟨N, c₁, G₁, o, p, lN, hN, hop, hN2, hGo, hGp, ho, hp, h₁⟩ :=
    exists_capped_annulus (Λ := Λ) hA a
  have hn (v : Λ) := pairEmbedding_tmul_ne_zero (h₁ v) hd (hb v)
  obtain ⟨Z, c₂, d₁, C, H', hZ, hpts, hlab⟩ := exists_star (Λ := Λ) (b' := p) (i' := w none)
    hD hY hA (a.injective.ne (by decide)) G₁ G hGp (hG none)
  obtain ⟨φ, κ, hκ, hφi, hφ, hV⟩ := exists_annulus_right V hN hY hop hN2 H' ho hp hn
  refine ⟨Z, c₂, C, φ, fun v => (κ v)⁻¹, hZ, fun v => inv_ne_zero (hκ v), fun k => ?_,
    fun l m h u => ?_⟩
  · have hz := (φ.2.apply_mem_points_iff _).2 (y k).2
    refine eq_of_map_collapse_eq G ((C.mem_points_iff _).1 hz).2
      (Finset.inr_mem_disjSum.2 (w (some k)).2) ((hpts ⟨_, hz⟩).symm.trans
        (Eq.trans ?_ (congrArg Sum.inr (hG (some k))).symm))
    by_cases hk : k = i
    · subst hk
      exact ((congrArg (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) ∘
        Sum.map id G₁.collapse) hφi).trans (congrArg (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
          hGo)).trans (congrArg Sum.inr (if_pos rfl).symm)
    · exact (congrArg (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) ∘
        Sum.map id G₁.collapse) (hφ _ (y.injective.ne hk))).trans
          (congrArg Sum.inr (if_neg hk).symm)
  · obtain ⟨m', h', k', hz⟩ := hlab _ _ _ _ _ (h₁ (l i)) h
    obtain ⟨g, hg, hgu⟩ := hV _ m' (l i) k'
    refine ⟨m', h', g, hg, ?_⟩
    rw [TensorProduct.tmul_smul]
    refine ((pairEmbedding V h').map_smul _ _).trans ((congrArg _ ((pairEmbedding_star
      (hz V hVU) (injective_pairComponent_disc V (h₁ (l i))) (injective_pairComponent_right V k' hN
        hop hN2 ?_) _ _ _).trans (hgu u))).trans (inv_smul_smul₀ (hκ (l i)) _))
    exact (ho _).trans ((LabelSet.dual_dual _).symm.trans (congrArg LabelSet.dual (hp _)).symm)

end Capped

variable (V : BordismB.ModularFunctor Λ)

/-- **A point of the unit may be glued in before or after** a sphere with three points, at any leg,
up to factors of the three labels. -/
theorem exists_pairEmbedding_swap_eq_smul (hV : HasSymmetricUnion V) {A A' Y W : MarkedSurface}
    (hA : IsSphere A) (hA' : IsSphere A') (hY : IsSphere Y) (a : Fin 3 ≃ A.points)
    (a' : Fin 3 ≃ A'.points) (y : Fin 3 ≃ Y.points) (w : Option (Fin 3) ≃ W.points) {i j : Fin 3}
    {c c' : _}
    (G : (A.union Y).Glueing (sumInl A Y (a 2)) (sumInr A Y (y i)) c W)
    (G' : (Y.union A').Glueing (sumInl Y A' (y j)) (sumInr Y A' (a' 2)) c' W)
    (hG : ∀ k, G.collapse (w k) = k.elim (Sum.inl (a 1).1) fun k =>
      if k = i then Sum.inl (a 0).1 else Sum.inr (y k).1)
    (hG' : ∀ k, G'.collapse (w k) = k.elim (Sum.inr (a' 1).1) fun k =>
      if k = j then Sum.inr (a' 0).1 else Sum.inl (y k).1)
    (b : ∀ v, V.obj (Labeled.mk A (![v, LabelSet.one, LabelSet.dual v] ∘ a.symm)))
    (b' : ∀ v, V.obj (Labeled.mk A' (![v, LabelSet.one, LabelSet.dual v] ∘ a'.symm)))
    (hb : ∀ v, b v ≠ 0) (hb' : ∀ v, b' v ≠ 0) :
    ∃ t : Fin 3 → Λ → ℂ, (∀ k v, t k v ≠ 0) ∧ ∀ (l : Fin 3 → Λ) (m : W.points → Λ)
      (h : IsPairLabelling (A := Labeled.mk A (![l i, LabelSet.one, LabelSet.dual (l i)] ∘ a.symm))
        (B := Labeled.mk Y (l ∘ y.symm)) (Z := Labeled.mk W m) G)
      (h' : IsPairLabelling (A := Labeled.mk Y (l ∘ y.symm))
        (B := Labeled.mk A' (![l j, LabelSet.one, LabelSet.dual (l j)] ∘ a'.symm))
        (Z := Labeled.mk W m) G')
      (u : V.obj (Labeled.mk Y (l ∘ y.symm))),
      pairEmbedding V h (b (l i) ⊗ₜ u) =
        (∏ k, t k (l k)) • pairEmbedding V h' (u ⊗ₜ b' (l j)) := by
  obtain ⟨d, hd⟩ := exists_disc_ne_zero V
  obtain ⟨Z, e, C, φ, κ, hZ, hκ, hφ, hx⟩ := exists_isCapped_left hA hY a hG hb hd
  obtain ⟨Z', e', C', φ', κ', hZ', hκ', hφ', hx'⟩ := exists_isCapped_right hV hA' hY a' hG' hb' hd
  obtain ⟨t, ht, hxx⟩ := exists_eq_smul_of_isCapped hY hZ' hd hφ hφ' hκ hκ' i j
  exact ⟨t, ht, fun l m h h' u => hxx l m u _ _ (hx l m h u) (hx' l m h' u)⟩

/-- **A point of the unit may be glued in at any leg** of a sphere with three points, which comes
first, up to factors of the three labels. -/
theorem exists_pairEmbedding_right_eq_smul (hV : HasSymmetricUnion V) {A A' Y W : MarkedSurface}
    (hA : IsSphere A) (hA' : IsSphere A') (hY : IsSphere Y) (a : Fin 3 ≃ A.points)
    (a' : Fin 3 ≃ A'.points) (y : Fin 3 ≃ Y.points) (w : Option (Fin 3) ≃ W.points) {i j : Fin 3}
    {c c' : _}
    (G : (Y.union A).Glueing (sumInl Y A (y i)) (sumInr Y A (a 2)) c W)
    (G' : (Y.union A').Glueing (sumInl Y A' (y j)) (sumInr Y A' (a' 2)) c' W)
    (hG : ∀ k, G.collapse (w k) = k.elim (Sum.inr (a 1).1) fun k =>
      if k = i then Sum.inr (a 0).1 else Sum.inl (y k).1)
    (hG' : ∀ k, G'.collapse (w k) = k.elim (Sum.inr (a' 1).1) fun k =>
      if k = j then Sum.inr (a' 0).1 else Sum.inl (y k).1)
    (b : ∀ v, V.obj (Labeled.mk A (![v, LabelSet.one, LabelSet.dual v] ∘ a.symm)))
    (b' : ∀ v, V.obj (Labeled.mk A' (![v, LabelSet.one, LabelSet.dual v] ∘ a'.symm)))
    (hb : ∀ v, b v ≠ 0) (hb' : ∀ v, b' v ≠ 0) :
    ∃ t : Fin 3 → Λ → ℂ, (∀ k v, t k v ≠ 0) ∧ ∀ (l : Fin 3 → Λ) (m : W.points → Λ)
      (h : IsPairLabelling (A := Labeled.mk Y (l ∘ y.symm))
        (B := Labeled.mk A (![l i, LabelSet.one, LabelSet.dual (l i)] ∘ a.symm))
        (Z := Labeled.mk W m) G)
      (h' : IsPairLabelling (A := Labeled.mk Y (l ∘ y.symm))
        (B := Labeled.mk A' (![l j, LabelSet.one, LabelSet.dual (l j)] ∘ a'.symm))
        (Z := Labeled.mk W m) G')
      (u : V.obj (Labeled.mk Y (l ∘ y.symm))),
      pairEmbedding V h (u ⊗ₜ b (l i)) =
        (∏ k, t k (l k)) • pairEmbedding V h' (u ⊗ₜ b' (l j)) := by
  obtain ⟨d, hd⟩ := exists_disc_ne_zero V
  obtain ⟨Z, e, C, φ, κ, hZ, hκ, hφ, hx⟩ := exists_isCapped_right hV hA hY a hG hb hd
  obtain ⟨Z', e', C', φ', κ', hZ', hκ', hφ', hx'⟩ := exists_isCapped_right hV hA' hY a' hG' hb' hd
  obtain ⟨t, ht, hxx⟩ := exists_eq_smul_of_isCapped hY hZ' hd hφ hφ' hκ hκ' i j
  exact ⟨t, ht, fun l m h h' u => hxx l m u _ _ (hx l m h u) (hx' l m h' u)⟩

end LevelVacua
