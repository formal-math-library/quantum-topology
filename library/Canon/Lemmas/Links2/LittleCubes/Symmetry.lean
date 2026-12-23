import Canon.Lemmas.InfinityCat.LittleCubesOperad
import Canon.Published2.LittleCubes.Symmetry

/-!
# The action of the signed permutations on the little cubes operad

The maps of operads `Published2.LittleCubes.conjOperad ε σ` commute with the structure map to
pointed finite sets and compose as the signed permutations do, so they are isomorphisms.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat

namespace Published2.LittleCubes

variable {k : ℕ} (ε ε' : Fin k → ℤˣ) (σ σ' : Equiv.Perm (Fin k))

theorem conj_one (c : RectEmb k) : conj 1 1 c = c :=
  RectEmb.ext rfl (funext fun i => by simp [conj, RectEmb.shift])

/-- Conjugating twice is conjugating with the composite of the signed permutations. -/
theorem conj_conj (c : RectEmb k) :
    conj ε' σ' (conj ε σ c) = conj (fun i => ε' i * ε (σ' i)) (σ * σ') c :=
  RectEmb.ext rfl (funext fun i => by simp [conj, RectEmb.shift, mul_assoc])

/-- The functor keeps the map of pointed sets of a morphism and conjugates its embeddings. -/
theorem underlying_conjFunctor_map {m n : CubeFam k} (f : m ⟶ n) :
    ((CoherentNerve.underlying (conjFunctor ε σ)).map f).1 =
      fun i => (f.1 i).map id fun s => ⟨s.1, conj ε σ s.2⟩ := by
  rw [CoherentNerve.underlying_map, CubeFam.homEquiv'_eq]
  refine (congrArg Subtype.val (CubeFam.homEquiv'_symm_eq _)).trans ?_
  rfl

/-- The functor keeps the map of pointed sets of a morphism. -/
theorem indexFunctor_map_conjFunctor {m n : CubeFam k} (f : m ⟶ n) :
    (CubeFam.indexFunctor k).map ((CoherentNerve.underlying (conjFunctor ε σ)).map f) =
      (CubeFam.indexFunctor k).map f := by
  have h := underlying_conjFunctor_map ε σ f
  refine funext fun i => ?_
  refine (congrArg (fun g => CubeFam.Slot.index (g i)) h).trans ?_
  change CubeFam.Slot.index (Sum.map _ _ (f.1 i)) = CubeFam.Slot.index (f.1 i)
  obtain _ | s := f.1 i <;> rfl

/-- The map of operads sends the edge of a morphism to the edge of its conjugate. -/
theorem conjOperad_app_edge {m n : CubeFam k} (f : m ⟶ n) :
    (conjOperad ε σ).app _ (LittleCubesOperad.edge f) =
      LittleCubesOperad.edge ((CoherentNerve.underlying (conjFunctor ε σ)).map f) := by
  refine (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans ?_
  refine congrArg (fun g : m ⟶ n => CoherentNerve.ofOrderFunctor (CoherentNerve.down 1 ⋙
    ComposableArrows.mk₁ g)) ?_
  refine (CoherentNerve.underlying_comp_map _ _ _).trans ?_
  exact congrArg (CoherentNerve.underlying (conjFunctor ε σ)).map
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)

/-- The map of operads is a map over the nerve of pointed finite sets. -/
theorem conjOperad_proj : conjOperad ε σ ≫ LittleCubesOperad.proj k = LittleCubesOperad.proj k := by
  ext d S
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  refine (congrArg (CubeFam.indexFunctor k).map (CoherentNerve.underlying_comp_map _ _ _)).trans ?_
  exact indexFunctor_map_conjFunctor ε σ _

/-- The functors compose as the signed permutations do. -/
theorem conjFunctor_comp : (conjFunctor ε σ).comp SSet (conjFunctor ε' σ') =
    conjFunctor (fun i => ε' i * ε (σ' i)) (σ * σ') := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun m n => (Category.comp_id _).trans ?_
  refine (TopCat.toSSet.map_comp _ _).symm.trans (congrArg TopCat.toSSet.map ?_)
  ext f
  refine Subtype.ext (funext fun i => ?_)
  change Sum.map _ _ (Sum.map _ _ (f.1 i)) = Sum.map _ _ (f.1 i)
  obtain _ | ⟨j, c⟩ := f.1 i
  · rfl
  · exact congrArg (fun c => (Sum.inr ⟨j, c⟩ : CubeFam.Slot k n)) (conj_conj ε ε' σ σ' c)

/-- The maps of operads compose as the signed permutations do. -/
theorem conjOperad_conjOperad :
    conjOperad ε σ ≫ conjOperad ε' σ' = conjOperad (fun i => ε' i * ε (σ' i)) (σ * σ') := by
  ext d S
  exact congrArg (EnrichedFunctor.comp SSet S) (conjFunctor_comp ε ε' σ σ')

/-- The identity acts as the identity. -/
theorem conjOperad_one : conjOperad 1 1 = 𝟙 (LittleCubesOperad k) := by
  have h : conjFunctor 1 1 = EnrichedFunctor.id SSet (CubeFam k) := by
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun m n => (Category.comp_id _).trans ?_
    refine (congrArg TopCat.toSSet.map ?_).trans (TopCat.toSSet.map_id _)
    ext f
    refine Subtype.ext (funext fun i => ?_)
    change Sum.map _ _ (f.1 i) = f.1 i
    obtain _ | ⟨j, c⟩ := f.1 i
    · rfl
    · exact congrArg (fun c => (Sum.inr ⟨j, c⟩ : CubeFam.Slot k n)) (conj_one c)
  ext d S
  refine (congrArg (EnrichedFunctor.comp SSet S) h).trans ?_
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ =>
    (Category.comp_id _).trans (Category.comp_id _)

/-- The inverse signed permutation acts as the inverse. -/
theorem conjOperad_comp_inverse :
    conjOperad ε σ ≫ conjOperad (fun i => ε (σ⁻¹ i)) σ⁻¹ = 𝟙 (LittleCubesOperad k) := by
  rw [conjOperad_conjOperad, mul_inv_cancel, ← conjOperad_one]
  exact congrArg (conjOperad · 1) (funext fun i => Int.units_mul_self _)

/-- The inverse signed permutation acts as the inverse. -/
theorem inverse_comp_conjOperad :
    conjOperad (fun i => ε (σ⁻¹ i)) σ⁻¹ ≫ conjOperad ε σ = 𝟙 (LittleCubesOperad k) := by
  rw [conjOperad_conjOperad, inv_mul_cancel, ← conjOperad_one]
  refine congrArg (conjOperad · 1) (funext fun i => ?_)
  exact (congrArg (ε i * ε ·) (σ.symm_apply_apply i)).trans (Int.units_mul_self _)

/-- The reflection of the interval does not act as the identity: it moves the right half. -/
theorem conjOperad_ne_id : conjOperad (-1) 1 ≠ 𝟙 (LittleCubesOperad 1) := by
  intro he
  let c : RectEmb 1 := .ofCoeff (fun _ => 1 / 2) (fun _ => 1 / 2) (by norm_num) (by norm_num)
  let f : CubeFam.Hom 1 1 1 :=
    ⟨fun _ => Sum.inr ⟨0, c⟩, fun _ _ _ _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  have h₁ := LittleCubesOperad.edge_injective
    ((conjOperad_app_edge (-1) 1 (m := (1 : ℕ)) (n := (1 : ℕ)) f).symm.trans
      (congrArg (fun g : LittleCubesOperad 1 ⟶ LittleCubesOperad 1 =>
        g.app (op ⦋1⦌) (LittleCubesOperad.edge f)) he))
  have h₂ := congrFun ((underlying_conjFunctor_map (-1) 1 (m := (1 : ℕ)) (n := (1 : ℕ)) f).symm.trans
    (congrArg Subtype.val h₁)) (0 : Fin 1)
  have h₃ : (⟨0, conj (-1) 1 c⟩ : Σ _ : Fin 1, RectEmb 1) = ⟨0, c⟩ := Sum.inr.inj h₂
  have h₄ : (((-1 : ℤˣ) : ℤ) : ℝ) * (1 / 2) = 1 / 2 :=
    congrFun (congrArg (fun s => s.2.shift) h₃) 0
  norm_num at h₄

end Published2.LittleCubes
