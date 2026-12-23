/-
The little discs without frames are the operad of rectilinear embeddings of the disc.
-/
import Canon.Lemmas.Links2.LittleDiscs.Operators
import Canon.Published3.InfinityCat.LittleDiscs

/-!
# Little discs without frames

The category of operators of the little discs in `ℝⁿ` with frames in the trivial group is the
topological category of operators of the rectilinear embeddings of the open unit disc of `ℝⁿ` in
itself. The ∞-operads of little discs are the homotopy coherent nerves of these two categories.

## Main results

* `Published2.LittleDiscs.exists_equivalence_littleDiscs`
-/

open CategoryTheory InfinityCat Metric Operad Set Topology

namespace Published2.LittleDiscs

variable {n : ℕ}

/-- The image of a rectilinear embedding of the disc is a ball. -/
theorem image_range_points {X Y : Published3.UnitDisc n} (d : X ⟶ Y) :
    Subtype.val '' range ((Published3.UnitDisc.points n).map d) =
      ball (LittleDisk.centre d) (LittleDisk.radius d) := by
  have hd := LittleDisk.radius_pos d
  ext v
  rw [mem_ball_iff_norm]
  constructor
  · rintro ⟨_, ⟨(w : ball (0 : EuclideanSpace ℝ (Fin n)) 1), rfl⟩, rfl⟩
    change ‖LittleDisk.radius d • w.1 + LittleDisk.centre d - LittleDisk.centre d‖ < _
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hd.le]
    exact mul_lt_of_lt_one_right hd (mem_ball_zero_iff.1 w.2)
  · intro hv
    refine ⟨_, ⟨⟨(LittleDisk.radius d)⁻¹ • (v - LittleDisk.centre d), ?_⟩, rfl⟩, ?_⟩
    · rwa [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hd.le,
        inv_mul_lt_iff₀ hd, mul_one]
    · change LittleDisk.radius d • (LittleDisk.radius d)⁻¹ • (v - LittleDisk.centre d) +
        LittleDisk.centre d = v
      rw [smul_inv_smul₀ hd.ne', sub_add_cancel]

/-- Rectilinear embeddings have disjoint images exactly if the little discs do not overlap. -/
theorem disjoint_range_points_iff {X X' Y : Published3.UnitDisc n} (d : X ⟶ Y) (e : X' ⟶ Y) :
    Disjoint (range ((Published3.UnitDisc.points n).map d))
      (range ((Published3.UnitDisc.points n).map e)) ↔
        LittleDisk.Apart (E := EuclideanSpace ℝ (Fin n)) d e := by
  rw [LittleDisk.Apart, ← image_range_points d, ← image_range_points e]
  exact (disjoint_image_iff Subtype.val_injective).symm

/-- A rectilinear embedding is injective. -/
theorem injective_points {X Y : Published3.UnitDisc n} (d : X ⟶ Y) :
    Function.Injective ((Published3.UnitDisc.points n).map d) := by
  intro (v : ball (0 : EuclideanSpace ℝ (Fin n)) 1) (w : ball (0 : EuclideanSpace ℝ (Fin n)) 1) h
  have h1 : LittleDisk.radius d • v.1 + LittleDisk.centre d =
    LittleDisk.radius d • w.1 + LittleDisk.centre d := congrArg Subtype.val h
  exact Subtype.ext (smul_right_injective _ (LittleDisk.radius_pos d).ne' (add_right_cancel h1))

/-- What an operation without frames does to a disc: the disc is discarded, or it is embedded in a
disc of the target. -/
def componentEquiv (l : ℕ) : Option (Fin l × LittleDisk (EuclideanSpace ℝ (Fin n)) × Unit) ≃
    PUnit.{1} ⊕ (Σ _ : Fin l, LittleDisk (EuclideanSpace ℝ (Fin n))) where
  toFun x := x.elim (Sum.inl PUnit.unit) fun y => Sum.inr ⟨y.1, y.2.1⟩
  invFun := Sum.elim (fun _ => none) fun y => some (y.1, y.2, ())
  left_inv x := by rcases x with _ | ⟨_, _, _⟩ <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ <;> rfl

/-- The components of an operation make a morphism of families. -/
theorem isHom_componentEquiv {m l : ℕ}
    (c : Operation (EuclideanSpace ℝ (Fin n)) Unit (Fin m) (Fin l)) :
    OperadicNerve.Fam.IsHom (U := Published3.UnitDisc.points n)
      (hC := Published3.UnitDisc.continuous_comp) (X := ⟨m, fun _ => PUnit.unit⟩)
      (Y := ⟨l, fun _ => PUnit.unit⟩) fun i => componentEquiv l (c.slot i) := by
  constructor
  · intro i j f _
    exact injective_points f
  · intro i i' j f f' hi h h'
    have h1 : c.slot i = some (j, f, ()) :=
      (componentEquiv l).injective
        (a₂ := some ((j, f, ()) : Fin l × LittleDisk (EuclideanSpace ℝ (Fin n)) × Unit)) h
    have h2 : c.slot i' = some (j, f', ()) :=
      (componentEquiv l).injective
        (a₂ := some ((j, f', ()) : Fin l × LittleDisk (EuclideanSpace ℝ (Fin n)) × Unit)) h'
    have h3 : LittleDisk.Apart (E := EuclideanSpace ℝ (Fin n)) f f' :=
      c.apart i i' j (f, ()) (f', ()) hi h1 h2
    exact (disjoint_range_points_iff (X := PUnit.unit) (X' := PUnit.unit) (Y := PUnit.unit)
      f f').2 h3

/-- The components of a composite of operations are the composites of their components. -/
theorem componentEquiv_bind {l m : ℕ}
    (x : Option (Fin l × LittleDisk (EuclideanSpace ℝ (Fin n)) × Unit))
    (F : Fin l → Option (Fin m × LittleDisk (EuclideanSpace ℝ (Fin n)) × Unit)) :
    componentEquiv m (x.bind fun y => (F y.1).map fun z =>
      (z.1, compDisc (1 : Unit →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] _)) z.2 y.2)) =
      Sum.elim (fun _ => Sum.inl PUnit.unit)
        (fun p => Sum.map id (fun q => ⟨q.1, q.2.comp p.2⟩) (componentEquiv m (F p.1)))
        (componentEquiv l x) := by
  rcases x with _ | ⟨j, d, _⟩
  · rfl
  · have hd : moveCentre (1 : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] _) d = d := rfl
    rcases h : F j with _ | ⟨k, e, _⟩ <;> simp [h, componentEquiv, compDisc, hd]

/-- The functor from the little discs without frames to the rectilinear embeddings of the disc. -/
def toLittleDiscs (n : ℕ) :
    UnframedOperators (EuclideanSpace ℝ (Fin n)) ⥤ Published3.LittleDiscs n where
  obj m := ⟨m, fun _ => PUnit.unit⟩
  map c := ⟨fun i => componentEquiv _ (c.slot i), isHom_componentEquiv c⟩
  map_id _ := rfl
  map_comp c c' := Subtype.ext (funext fun i => componentEquiv_bind (c.slot i) c'.slot)

/-- Frames in the trivial group do not change the space of little discs. -/
def discHomeomorph (l : ℕ) : (Unit ⊕ (Σ _ : Fin l, LittleDisk (EuclideanSpace ℝ (Fin n)) × Unit)) ≃ₜ
    PUnit.{1} ⊕ (Σ _ : Fin l, LittleDisk (EuclideanSpace ℝ (Fin n))) where
  toFun := Sum.map id fun x => ⟨x.1, x.2.1⟩
  invFun := Sum.map id fun x => ⟨x.1, x.2, ()⟩
  left_inv x := by rcases x with _ | ⟨_, _, _⟩ <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ <;> rfl
  continuous_toFun := continuous_id.sumMap <| continuous_sigma fun _ =>
    continuous_sigmaMk.comp continuous_fst
  continuous_invFun := continuous_id.sumMap <| continuous_sigma fun _ =>
    continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)

/-- The functor is a homeomorphism on the spaces of morphisms. -/
theorem isHomeomorph_map_toLittleDiscs (X Y : UnframedOperators (EuclideanSpace ℝ (Fin n))) :
    IsHomeomorph fun c : X ⟶ Y => (toLittleDiscs n).map c := by
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨⟨?_, fun c c' h => ?_⟩, fun G => ?_⟩
  · have h := (Homeomorph.piCongrRight fun _ : Fin X => discHomeomorph (n := n) Y).isInducing.comp
      Operation.isInducing_code_slot
    refine (IsInducing.subtypeVal.of_comp_iff).1 ((congrArg _ ?_).mpr h)
    funext c i
    change componentEquiv Y (c.slot i) = discHomeomorph Y (Operation.code (c.slot i))
    rcases c.slot i with _ | ⟨_, _, _⟩ <;> rfl
  · refine Operation.ext (funext fun i => (componentEquiv _).injective ?_)
    exact congrFun (congrArg Subtype.val h) i
  · refine ⟨⟨fun i => (componentEquiv _).symm (G.1 i), fun i i' j d d' hi h h' => ?_⟩, ?_⟩
    · have h1 := (componentEquiv _).symm_apply_eq.1 h
      have h2 := (componentEquiv _).symm_apply_eq.1 h'
      exact (disjoint_range_points_iff (X := PUnit.unit) (X' := PUnit.unit) (Y := PUnit.unit)
        d.1 d'.1).1 (G.2.2 i i' j d.1 d'.1 hi h1 h2)
    · exact Subtype.ext (funext fun i => (componentEquiv _).apply_symm_apply _)

/-- **The little discs without frames are the rectilinear embeddings of the disc.** The two
topological categories, whose homotopy coherent nerves are the ∞-operads of little discs, are
equivalent by a functor that keeps the number of discs and is a homeomorphism on the spaces of
morphisms. -/
theorem exists_equivalence_littleDiscs (n : ℕ) :
    ∃ F : UnframedOperators (EuclideanSpace ℝ (Fin n)) ⥤ Published3.LittleDiscs n,
      F.IsEquivalence ∧ (∀ m : ℕ, (F.obj m).1 = m) ∧
        ∀ X Y, IsHomeomorph fun c : X ⟶ Y => F.map c := by
  have h := fun X Y => isHomeomorph_map_toLittleDiscs (n := n) X Y
  refine ⟨toLittleDiscs n, ?_, fun _ => rfl, h⟩
  have : (toLittleDiscs n).Faithful := ⟨fun hc => (h _ _).injective hc⟩
  have : (toLittleDiscs n).Full := ⟨fun {X Y} => (h X Y).surjective⟩
  have : (toLittleDiscs n).EssSurj := ⟨fun Z => ⟨Z.1, ⟨Iso.refl _⟩⟩⟩
  exact { }

end Published2.LittleDiscs
