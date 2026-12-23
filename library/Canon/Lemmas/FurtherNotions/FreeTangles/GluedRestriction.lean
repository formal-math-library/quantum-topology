import Canon.HigherCat.Cell
import Canon.Lemmas.HigherCat.FreeMonoidNerve
import Canon.Lemmas.FurtherNotions.FreeTangles.PointedSquares

/-!
# Pointed maps out of the walking loop and of the natural numbers

The walking loop is the walking edge with its ends identified, so the pointed maps out of it are the
endomorphisms of the base object.  Into a Segal space the delooped natural numbers have the same
pointed maps.

## Main results

* `FurtherNotions.FreeTangles.isWeakEquivalence_map_loop`
* `FurtherNotions.FreeTangles.exists_isWeakEquivalence_map_chains`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.FreeMonoidNerve

namespace FurtherNotions.FreeTangles

variable {r : ℕ}

/-- The sum of the lengths of the entries of the walking edge in the first direction is one. -/
theorem sum_len_line (p : ℕ) : ∑ i, ((line (r := r)).obj ⦋p⦌ i).len = p := by
  rw [Fin.sum_univ_succ]
  exact (congrArg (p + ·) (Finset.sum_eq_zero fun _ _ => rfl)).trans (Nat.add_zero p)

/-- An edge of the walking edge lies in its boundary exactly when it is constant. -/
theorem mem_boundary_iff {m : (Fin (r + 1) → SimplexCategory)ᵒᵖ}
    (f : (simplex.{u} (r := r) 1).obj m) :
    f ∈ (representableBoundaryPresheaf.{u} ((line (r := r)).obj ⦋1⦌)).obj m ↔
      val f 0 = val f (Fin.last _) := by
  constructor
  · rintro ⟨S, g, h, hS, hf⟩
    rw [sum_len_line, Nat.lt_one_iff, Finset.sum_eq_zero_iff] at hS
    have h0 := hS 0 (Finset.mem_univ 0)
    have hsub : Subsingleton (Fin ((S 0).len + 1)) := by
      rw [h0]
      exact inferInstanceAs (Subsingleton (Fin 1))
    have e : f.down = g ≫ h := hf
    change ((f.down 0).toOrderHom 0 : ℕ) = ((f.down 0).toOrderHom (Fin.last _) : ℕ)
    rw [e]
    exact congrArg (fun x => (((h 0).toOrderHom x : Fin (1 + 1)) : ℕ)) (Subsingleton.elim _ _)
  · intro h
    refine ⟨zeroIndex _, toZero _, fun i => SimplexCategory.const _ _ ((f.down i).toOrderHom 0),
      ?_, ?_⟩
    · rw [sum_len_line]
      exact Nat.lt_one_iff.2 (Finset.sum_eq_zero fun _ _ => rfl)
    · refine hom_line_ext fun i => ?_
      have h₁ := val_mono f (Fin.zero_le i)
      have h₂ := val_mono f (Fin.le_last i)
      change val f i = val f 0
      omega

/-- The simplices of the walking edge name the chains of numbers that rise by at most one. -/
def loop : simplex.{u} (r := r) 1 ⟶ (risingAtMost.{u} (r := r) 1).toFunctor :=
  Subfunctor.lift (chainMap 1) (by
    rintro _ _ ⟨q, rfl⟩
    exact (Nat.sub_le _ _).trans (val_le q (Fin.last _)))

/-- The constant chain, in a subdiagram of the chains. -/
def constantChain (p : ℕ) : (Functor.const (Ix r)).obj (ULift.{u} PUnit.{1}) ⟶
    (risingAtMost.{u} (r := r) p).toFunctor where
  app _ := ↾fun _ => ⟨ofSeq ⟨fun _ => 0, monotone_const⟩, Nat.zero_le p⟩
  naturality _ _ _ := by
    ext
    refine Subtype.ext (chains_ext fun _ => ?_)
    rfl

/-- The only map from the boundary of a cell to a point. -/
def boundaryToPoint (c : Fin (r + 1) → SimplexCategory) :
    (representableBoundaryPresheaf.{u} c).toFunctor ⟶
      (Functor.const (Ix r)).obj (ULift.{u} PUnit.{1}) where
  app _ := ↾fun _ => ⟨PUnit.unit⟩

/-- The ends of the walking loop are its vertex. -/
theorem ι_comp_loop : ((representableBoundaryPresheaf.{u} (line.obj ⦋1⦌)).ι :
      _ ⟶ simplex.{u} (r := r) 1) ≫ loop = boundaryToPoint _ ≫ constantChain 1 := by
  ext d q
  refine Subtype.ext (chains_ext fun i => ?_)
  have h := (mem_boundary_iff q.1).1 q.2
  have h₁ := val_mono q.1 (Fin.zero_le i)
  have h₂ := val_mono q.1 (Fin.le_last i)
  change val q.1 i - val q.1 0 = 0
  omega

/-- The walking loop is the walking edge with its ends identified. -/
theorem isPullback_loop (X : Ix r ⥤ SSet.{u}) :
    IsPullback (coherentNat.res (loop.{u} (r := r)) X) (coherentNat.res (constantChain 1) X)
      (coherentNat.res (T := simplex.{u} (r := r) 1)
        (representableBoundaryPresheaf.{u} (line.obj ⦋1⦌)).ι X)
      (coherentNat.res (boundaryToPoint (line.obj ⦋1⦌)) X) := by
  refine coherentNat.isPullback_precomp_of_glued (T := simplex.{u} (r := r) 1)
    (representableBoundaryPresheaf.{u} (line.obj ⦋1⦌)).ι (boundaryToPoint (line.obj ⦋1⦌)) loop
    (constantChain 1) ι_comp_loop ?_ ?_ ?_
  · rintro d ⟨x, hx⟩
    have hb : ∀ i, height x i ≤ 1 := fun i => (height_mono x (Fin.le_last i)).trans hx
    refine ⟨ULift.up (toLine ⟨height x, height_mono x⟩ hb), Subtype.ext (chains_ext fun i => ?_)⟩
    change height x i - height x 0 = height x i
    rw [height_zero, Nat.sub_zero]
  · intro d _
    refine ⟨⟨ULift.up (toLine ⟨fun _ => 0, monotone_const⟩ fun _ => Nat.zero_le 1),
      (mem_boundary_iff _).2 rfl⟩, rfl⟩
  · intro d q q' e
    have e' : ∀ i, val q i - val q 0 = val q' i - val q' 0 := fun i =>
      congrArg (fun x => height x i) (congrArg Subtype.val e)
    by_cases h : val q 0 = val q (Fin.last _)
    · have := e' (Fin.last _)
      have h₁ := val_mono q' (Fin.zero_le (Fin.last _))
      exact Or.inr ⟨⟨q, (mem_boundary_iff q).2 h⟩, ⟨q', (mem_boundary_iff q').2 (by omega)⟩, rfl,
        rfl, rfl⟩
    · refine Or.inl (ULift.ext _ _ (hom_line_ext fun i => ?_))
      change val q i = val q' i
      have h₁ := e' i
      have h₂ := e' (Fin.last _)
      have h₃ := val_le q (Fin.last _)
      have h₄ := val_le q' (Fin.last _)
      have h₅ := val_mono q (Fin.zero_le (Fin.last _))
      have h₆ := val_mono q (Fin.zero_le i)
      have h₇ := val_mono q' (Fin.zero_le i)
      omega

variable {X : NUpleSimplicialSpace.{u} (r + 1)} (hK : ∀ d, SSet.KanComplex (X.obj d))

include hK

/-- **Pointed maps out of the walking loop are the endomorphisms of the base object.** -/
theorem isWeakEquivalence_map_loop (x : X.Obj) : IsWeakEquivalence
    (pointedMapSpace.map (j := Functor.whiskerRight (constantChain.{u} (r := r) 1) discrete)
      (i := representableBoundaryι ((line (r := r)).obj ⦋1⦌))
      (Functor.whiskerRight (boundaryToPoint _) discrete) (Functor.whiskerRight loop discrete)
      (congrArg (Functor.whiskerRight · discrete) ι_comp_loop) X x) := by
  have sq := isPullback_loop X
  have := fibration_res hK (T := simplex.{u} (r := r) 1)
    (representableBoundaryPresheaf.{u} (line.obj ⦋1⦌)).ι fun _ _ _ e => Subtype.ext e
  have : ∀ E : NUpleSimplicialSpace.{u} (r + 1), SSet.KanComplex (coherentNat E X) := fun _ =>
    coherentNat.kanComplex_of_kanComplex hK
  exact isWeakEquivalence_map_of_isHomotopyPullback _ hK (.of_isWeakEquivalence_lift sq.w
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq)) x

/-- **Pointed maps out of the natural numbers into a Segal space are the endomorphisms of the base
object.** -/
theorem isWeakEquivalence_map_chains (hS : IsSegalSpace (line.op ⋙ X)) (x : X.Obj) :
    IsWeakEquivalence (pointedMapSpace.map
      (j := Functor.whiskerRight (constantChain.{u} (r := r) 1 ≫ (risingAtMost 1).ι) discrete)
      (i := representableBoundaryι ((line (r := r)).obj ⦋1⦌))
      (Functor.whiskerRight (boundaryToPoint _) discrete)
      (Functor.whiskerRight (chainMap 1) discrete)
      (congrArg (Functor.whiskerRight · discrete) (ι_comp_loop =≫ (risingAtMost 1).ι)) X x) := by
  have h := isWeakEquivalence_map_of_isWeakEquivalence (C := X)
    (i := Functor.whiskerRight (constantChain.{u} (r := r) 1) discrete)
    (j := Functor.whiskerRight (constantChain.{u} (r := r) 1 ≫ (risingAtMost 1).ι) discrete)
    (f₀ := 𝟙 _) (f := Functor.whiskerRight (risingAtMost 1).ι discrete) rfl hK
    (by rw [coherentNat.precomp_id]; exact isWeakEquivalence_id _)
    (isWeakEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_chains hK hS)) x
  exact isWeakEquivalence_map_comp h (isWeakEquivalence_map_loop hK x) (Category.comp_id _) rfl _

omit hK in
/-- The map that names the generator sends a simplex to its chain. -/
theorem desc_generator {a : (chains.{u} (r := r)).obj (op (line.obj ⦋1⦌))}
    (ha : ∀ i : Fin 2, height a i = (i : ℕ)) :
    representable.desc (C := chains.{u} (r := r) ⋙ discrete) a =
      Functor.whiskerRight (chainMap 1) discrete := by
  ext d m q
  refine chains_ext fun i => ?_
  let f : d.unop ⟶ line.obj ⦋1⦌ := ULift.down (α := d.unop ⟶ _) q
  exact Nat.eq_sub_of_add_eq' ((congrArg (· + height (chains.map f.op a) i)
    (ha ((f 0).toOrderHom 0))).symm.trans ((height_map f.op a i).trans (ha ((f 0).toOrderHom i))))

omit hK in
/-- The natural numbers have only one base. -/
theorem eq_whiskerRight_constantChain
    (j : (Functor.const (Ix r)).obj (ULift.{u} PUnit.{1}) ⋙ discrete ⟶ chains ⋙ discrete) :
    j = Functor.whiskerRight (constantChain 1 ≫ (risingAtMost 1).ι) discrete := by
  ext d m q
  refine chains_ext fun i => ?_
  let f : op (zeroIndex (r + 1)) ⟶ d := (toZero d.unop).op
  have e := congrArg (fun t => t.app m q) (j.naturality f)
  have h := height_map f ((j.app (op (zeroIndex _))).app m q) i
  have hi : (f.unop 0).toOrderHom 0 = (f.unop 0).toOrderHom i :=
    Subsingleton.elim (α := Fin 1) _ _
  rw [hi] at h
  refine (congrArg (fun y => height y i) e).trans ?_
  exact Nat.add_left_cancel (h.trans (Nat.add_zero _).symm)

omit hK in
/-- **The natural numbers are free on one among Segal spaces.** The boundary of the generator lies
in the base, and restriction to the generator is a weak equivalence from the pointed maps into a
Segal space to the endomorphisms of the base object. -/
theorem exists_isWeakEquivalence_map_chains {c : Fin (r + 1) → SimplexCategory}
    (hc : c = line.obj ⦋1⦌)
    (j : (Functor.const (Ix r)).obj (ULift.{u} PUnit.{1}) ⋙ discrete ⟶ chains ⋙ discrete)
    {a : (chains.{u} (r := r)).obj (op c)} (ha : ∀ i, height a i = (i : ℕ)) :
    ∃ (b : representableBoundary.{u} c ⟶
        (Functor.const (Ix r)).obj (ULift.{u} PUnit.{1}) ⋙ discrete)
      (hb : representableBoundaryι c ≫ representable.desc (C := chains.{u} (r := r) ⋙ discrete) a =
        b ≫ j),
      ∀ X : NUpleSimplicialSpace.{u} (r + 1), (∀ d, SSet.KanComplex (X.obj d)) →
        IsSegalSpace (line.op ⋙ X) → ∀ x : X.Obj,
          IsWeakEquivalence (pointedMapSpace.map b _ hb X x) := by
  subst hc
  obtain rfl := eq_whiskerRight_constantChain j
  rw [desc_generator ha]
  exact ⟨_, _, fun X hK hS x => isWeakEquivalence_map_chains hK hS x⟩

end FurtherNotions.FreeTangles
