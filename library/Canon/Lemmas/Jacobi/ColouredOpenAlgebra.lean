import Canon.Jacobi.ColouredOpenAlgebra
import Canon.Jacobi.Algebra
import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.Wheeling.SiteEmb

/-!
# The algebra of coloured open Jacobi diagrams: laws and small diagrams

The product of the algebra `B(p)` of `p`-coloured open Jacobi diagrams is the disjoint union of
diagrams; it is commutative and adds the degrees. A linear map out of `B(p)` is the same as a
function on `p`-coloured diagrams that respects the identification of diagrams and the relations
AS and IHX. For one colour the algebra is the algebra `B` of open Jacobi diagrams, and without
colours it consists of the multiples of the empty diagram. A strut is determined by the colours
of its two ends, and a tripod with two legs of the same colour vanishes.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram SmallDiagram

namespace colouredOpenAlgebra

variable (k : Type*) [CommRing k] (p : ℕ)

theorem one_def : (1 : colouredOpenAlgebra k p) = of k (colourKinds p) (empty (Colour p)) :=
  rfl

/-- The class of a `p`-coloured diagram, as an element of the algebra `B(p)`. -/
def cls (D : TangleDiagram (Colour p)) : colouredOpenAlgebra k p :=
  of k (colourKinds p) D

/-- The product of the classes of two diagrams is the class of their disjoint union. -/
theorem of_mul_of (D E : TangleDiagram (Colour p)) :
    (of k (colourKinds p) D : colouredOpenAlgebra k p) * of k (colourKinds p) E =
      of k (colourKinds p) (D.stack E) :=
  stack_of_of k _ _ D E

variable {p}

/-- The two disjoint unions of two coloured diagrams are identified: at a colour the order of
the legs does not matter. -/
theorem iso_stack_comm (D E : TangleDiagram (Colour p)) :
    Iso (colourKinds p) (D.stack E) (E.stack D) :=
  ⟨Equiv.sumComm D.V E.V, Equiv.sumComm D.L E.L, Diagram.sum_comm D.graph E.graph, fun t =>
    SameLegs.congr rfl (legs_sumComm (D.legs t) (E.legs t))
      (SameLegs.append_comm (c := colourKinds p t) (by unfold colourKinds; decide) _ _)⟩

variable (p)

/-- The disjoint union of coloured open diagrams is commutative. -/
theorem mul_comm (a b : colouredOpenAlgebra k p) : a * b = b * a := by
  induction a using induction_on with
  | h0 => rw [zero_mul, mul_zero]
  | hof D =>
    induction b using induction_on with
    | h0 => rw [zero_mul, mul_zero]
    | hof E =>
      rw [of_mul_of, of_mul_of]
      exact (of_iso (iso_stack_comm D E)).symm
    | hadd b b' hb hb' => rw [mul_add, add_mul, hb, hb']
    | hsmul r b hb => rw [mul_smul_comm, smul_mul_assoc, hb]
  | hadd a a' ha ha' => rw [mul_add, add_mul, ha, ha']
  | hsmul r a ha => rw [mul_smul_comm, smul_mul_assoc, ha]

/-- The degrees of two factors add up. -/
theorem mul_mem_degreePart {i j : ℕ} {a b : colouredOpenAlgebra k p}
    (ha : a ∈ degreePart k (colourKinds p) i) (hb : b ∈ degreePart k (colourKinds p) j) :
    a * b ∈ degreePart k (colourKinds p) (i + j) :=
  stack_mem_degreePart k _ _ ha hb

/-- A function on `p`-coloured diagrams that takes equal values on identified diagrams and
respects the relations AS and IHX extends to exactly one linear map on `B(p)`: the space has no
further relations. -/
theorem existsUnique_linearMap {M : Type*} [AddCommGroup M] [Module k M]
    (f : TangleDiagram (Colour p) → M)
    (hiso : ∀ D E, TangleDiagram.Iso (colourKinds p) D E → f E = f D)
    (has : ∀ (D : TangleDiagram (Colour p)) (v : D.V) (i j : Fin 3), i ≠ j →
      f (D.swapSlots v i j) = - f D)
    (hihx : ∀ (D : TangleDiagram (Colour p)) (v w : D.V)
      (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w →
      f D = f (D.ihxSwap v w 1 hD (by decide)) + f (D.ihxSwap v w 2 hD (by decide))) :
    ∃! F : colouredOpenAlgebra k p →ₗ[k] M, ∀ D, F (of k (colourKinds p) D) = f D := by
  have hne : ∀ s : Colour p, colourKinds p s = SiteKind.asterisk := fun _ => rfl
  refine ⟨lift f hiso has hihx
    (fun D s _ _ _ _ _ hs _ => absurd hs (by rw [hne]; decide))
    (fun D s _ hs _ => absurd hs (by rw [hne]; decide)), fun D => lift_of _ _ _ _ _ _ D,
    fun G hG => hom_ext fun D => ?_⟩
  rw [hG]
  exact (lift_of _ _ _ _ _ _ D).symm

/-- The scalars embed into `B(p)`: the multiples of the empty diagram are told apart by the
functional that reads off the coefficient of the diagram without vertices. -/
theorem algebraMap_injective : Function.Injective (algebraMap k (colouredOpenAlgebra k p)) := by
  intro c d h
  have h' := congrArg (vertexFree k (colourKinds p) 0) h
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
    one_def, vertexFree_of, if_pos ⟨rfl, rfl⟩, smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h'
  exact h'

/-! ### No colour and one colour -/

/-- Without colours there is only the empty diagram: `B(0)` consists of the multiples of the
unit. -/
theorem eq_smul_one (x : colouredOpenAlgebra k 0) : ∃ c : k, x = c • 1 := by
  induction x using induction_on with
  | h0 => exact ⟨0, (zero_smul k _).symm⟩
  | hof D =>
    have : IsEmpty D.L := ⟨fun l => (D.legs_cover l).choose.elim0⟩
    have : IsEmpty D.V := ⟨fun v => isEmptyElim (D.linked_leg v).choose⟩
    exact ⟨1, by rw [one_smul, one_def, of_iso (iso_empty_of_isEmpty D)]⟩
  | hadd x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, (add_smul c d _).symm⟩
  | hsmul r x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨r * c, (mul_smul r c _).symm⟩

theorem isPartialInv_unit : Function.IsPartialInv (fun _ : Colour 1 => ())
    (fun _ : Unit => some (0 : Colour 1)) :=
  fun _ _ => ⟨fun _ => rfl, fun _ => congrArg some (Subsingleton.elim _ _)⟩

theorem isPartialInv_fin_one : Function.IsPartialInv (fun _ : Unit => (0 : Colour 1))
    (fun _ : Colour 1 => some ()) :=
  fun _ _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩

/-- A one-coloured diagram as an open diagram. -/
def toOpenLinear : colouredOpenAlgebra k 1 →ₗ[k] OpenSpace k :=
  embedSites k (colourKinds 1) (fun _ : Unit => SiteKind.asterisk) isPartialInv_unit
    fun _ => rfl

/-- An open diagram as a one-coloured diagram. -/
def ofOpenLinear : OpenSpace k →ₗ[k] colouredOpenAlgebra k 1 :=
  embedSites k (fun _ : Unit => SiteKind.asterisk) (colourKinds 1) isPartialInv_fin_one
    fun _ => rfl

theorem toOpenLinear_of (D : TangleDiagram (Colour 1)) :
    toOpenLinear k (of k (colourKinds 1) D) = of k _ (D.embedSites isPartialInv_unit) :=
  embedSites_of k _ _ _ _ D

theorem ofOpenLinear_of (D : TangleDiagram Unit) :
    ofOpenLinear k (of k _ D) = of k (colourKinds 1) (D.embedSites isPartialInv_fin_one) :=
  embedSites_of k _ _ _ _ D

theorem toOpenLinear_ofOpenLinear (x : OpenSpace k) : toOpenLinear k (ofOpenLinear k x) = x := by
  induction x using induction_on with
  | h0 => rw [map_zero, map_zero]
  | hof D =>
    rw [ofOpenLinear_of, toOpenLinear_of]
    exact of_iso (Iso.of_same rfl (fun _ => rfl) ..)
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

theorem ofOpenLinear_toOpenLinear (x : colouredOpenAlgebra k 1) :
    ofOpenLinear k (toOpenLinear k x) = x := by
  induction x using induction_on with
  | h0 => rw [map_zero, map_zero]
  | hof D =>
    rw [toOpenLinear_of, ofOpenLinear_of]
    exact of_iso (Iso.of_same rfl (fun s => by rw [Subsingleton.elim s 0]; rfl) ..)
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

variable [Invertible (2 : k)]

theorem toOpenLinear_one : toOpenLinear k 1 = 1 := by
  rw [one_def, toOpenLinear_of, OpenSpace.one_def]
  exact of_iso (iso_embedSites_empty _ isPartialInv_unit)

theorem toOpenLinear_mul (a b : colouredOpenAlgebra k 1) :
    toOpenLinear k (a * b) = toOpenLinear k a * toOpenLinear k b := by
  induction a using induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hof D =>
    induction b using induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hof E =>
      rw [of_mul_of, toOpenLinear_of, toOpenLinear_of, toOpenLinear_of, OpenSpace.of_mul_of,
        of_iso (iso_embedSites_stack (fun _ : Unit => SiteKind.asterisk) D E
          isPartialInv_unit)]
      refine of_iso (Iso.of_same rfl (fun t => ?_) _ _ _ _ _ _ _ _)
      cases t
      rfl
    | hadd b b' hb hb' => rw [mul_add, map_add, map_add, mul_add, hb, hb']
    | hsmul r b hb => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hb]
  | hadd a a' ha ha' => rw [add_mul, map_add, map_add, add_mul, ha, ha']
  | hsmul r a ha => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, ha]

/-- For one colour the algebra of coloured open diagrams is the algebra `B` of open Jacobi
diagrams: a one-coloured diagram is read as an open diagram. -/
def toOpen : colouredOpenAlgebra k 1 ≃ₐ[k] OpenSpace k :=
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap (toOpenLinear k) (ofOpenLinear k)
      (LinearMap.ext (toOpenLinear_ofOpenLinear k)) (LinearMap.ext (ofOpenLinear_toOpenLinear k)))
    (toOpenLinear_one k) (toOpenLinear_mul k)

theorem toOpen_of (D : TangleDiagram (Colour 1)) :
    toOpen k (of k (colourKinds 1) D) = of k _ (D.embedSites isPartialInv_unit) :=
  toOpenLinear_of k D

/-! ### Struts and tripods -/

omit [Invertible (2 : k)]

variable {p}

/-- At a colour two lists of legs place the legs in the same way when they differ by a
reordering. -/
theorem sameLegs_iff_perm {α : Type*} (s : Colour p) (l l' : List α) :
    (colourKinds p s).SameLegs l l' ↔ l.Perm l' :=
  Iff.rfl

/-- Bijections of the trivalent and of the univalent vertices that carry the edges and the cyclic
orders of a coloured diagram to those of another one and preserve the colours identify the two
diagrams. -/
theorem iso_of_equiv {D E : TangleDiagram (Colour p)} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (hpair : ∀ x, E.graph.pair (halfEdgeEquiv f g x) = halfEdgeEquiv f g (D.graph.pair x))
    (hcol : ∀ (s : Colour p) (l : D.L), g l ∈ E.legs s ↔ l ∈ D.legs s) :
    Iso (colourKinds p) D E :=
  Iso.of_pair f g hpair fun s => by
    rw [sameLegs_iff_perm]
    refine (List.perm_ext_iff_of_nodup (E.legs_nodup s)
      ((D.legs_nodup s).map g.injective)).mpr fun x => ?_
    obtain ⟨l, rfl⟩ := g.surjective x
    rw [hcol, List.mem_map_of_injective g.injective]

/-- The strut with ends of the colours `a` and `b` is the strut with ends of the colours `b`
and `a`. -/
theorem iso_strandChord_comm (a b : Colour p) :
    Iso (colourKinds p) (strandChord a b) (strandChord b a) := by
  refine Iso.of_pair (D := strandChord a b) (E := strandChord b a) (Equiv.refl Empty)
    (Equiv.swap (0 : Fin 2) (1 : Fin 2))
    (fun x => by
      rcases x with ⟨v, _⟩ | l
      · exact v.elim
      · fin_cases l <;> rfl)
    fun s => ?_
  rw [sameLegs_iff_perm]
  change ((if s = b then [(0 : Fin 2)] else []) ++ (if s = a then [1] else [])).Perm
    (((if s = a then [(0 : Fin 2)] else []) ++ (if s = b then [1] else [])).map
      (Equiv.swap (0 : Fin 2) 1))
  split_ifs <;> decide

/-- The number of ends of a strut at each colour. -/
theorem numLegs_strandChord (a b s : Colour p) :
    (strandChord a b).numLegs s = (if s = a then 1 else 0) + (if s = b then 1 else 0) := by
  change ((if s = a then [(0 : Fin 2)] else []) ++ (if s = b then [1] else [])).length = _
  split_ifs <;> rfl

/-- Over a nontrivial ring two struts have the same class exactly when their ends have the same
two colours. -/
theorem of_strandChord_eq_iff [Nontrivial k] (a b c d : Colour p) :
    of k (colourKinds p) (strandChord a b) = of k (colourKinds p) (strandChord c d) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    by_contra hne
    refine of_ne_of_numLegs_ne k (colourKinds p) (strandChord a b) (strandChord c d) rfl rfl
      (fun hn => hne ?_) h
    have key : ∀ s : Colour p, (if s = a then 1 else 0) + (if s = b then 1 else 0) =
        (if s = c then 1 else 0) + (if s = d then 1 else 0) := fun s => by
      have hs := congrFun hn s
      rwa [numLegs_strandChord, numLegs_strandChord] at hs
    by_cases hac : a = c
    · refine Or.inl ⟨hac, ?_⟩
      subst hac
      by_contra hbd
      have hb := key b
      rw [if_pos (rfl : b = b), if_neg hbd] at hb
      omega
    · have had : a = d := by
        by_contra had
        have ha := key a
        rw [if_pos (rfl : a = a), if_neg hac, if_neg had] at ha
        omega
      subst had
      refine Or.inr ⟨rfl, ?_⟩
      by_contra hbc
      have hc := key c
      rw [if_pos (rfl : c = c), if_neg (fun e : c = b => hbc e.symm)] at hc
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (of_iso (iso_strandChord_comm a b)).symm

/-- Over a nontrivial ring a strut is not a multiple of the empty diagram: the functional that
reads off the coefficient of the diagrams without trivalent vertices that have the numbers of
legs of the strut at the colours is `1` on the strut and `0` on the unit. -/
theorem of_strandChord_ne_smul_one [Nontrivial k] (a b : Colour p) (c : k) :
    of k (colourKinds p) (strandChord a b) ≠ c • (1 : colouredOpenAlgebra k p) := by
  classical
  intro h
  have h1 := congrArg (legCount k (colourKinds p)
    fun m : Colour p → ℕ => if m = (strandChord a b).numLegs then (1 : k) else 0) h
  have hne : (empty (Colour p)).numLegs ≠ (strandChord a b).numLegs := fun e => by
    have ha := congrFun e a
    rw [numLegs_strandChord, if_pos rfl] at ha
    have h0 : (empty (Colour p)).numLegs a = 0 := rfl
    omega
  have hV : Fintype.card (strandChord a b).V = 0 := rfl
  have hV' : Fintype.card (empty (Colour p)).V = 0 := rfl
  rw [one_def, map_smul, legCount_of, legCount_of, if_pos hV, if_pos hV', if_pos rfl, if_neg hne,
    smul_zero] at h1
  exact one_ne_zero h1

/-- A tripod with two legs of the same colour is identified with the tripod in which the cyclic
order at the vertex is reversed. -/
theorem iso_strandTripod_swapSlots (a c : Colour p) :
    Iso (colourKinds p) (strandTripod a a c) ((strandTripod a a c).swapSlots () 0 1) := by
  refine Iso.of_pair (D := strandTripod a a c) (E := (strandTripod a a c).swapSlots () 0 1)
    (Equiv.refl Unit) (Equiv.swap (0 : Fin 3) (1 : Fin 3))
    (fun x => by
      rcases x with ⟨⟨⟩, i⟩ | l
      · fin_cases i <;> rfl
      · fin_cases l <;> rfl)
    fun s => ?_
  rw [sameLegs_iff_perm]
  change ((if s = a then [(0 : Fin 3)] else []) ++ ((if s = a then [1] else []) ++
      (if s = c then [2] else []))).Perm
    (((if s = a then [(0 : Fin 3)] else []) ++ ((if s = a then [1] else []) ++
      (if s = c then [2] else []))).map (Equiv.swap (0 : Fin 3) 1))
  split_ifs <;> decide

/-- When 2 is invertible, a tripod with two legs of the same colour vanishes. -/
theorem of_strandTripod_eq_zero [Invertible (2 : k)] (a c : Colour p) :
    of k (colourKinds p) (strandTripod a a c) = 0 := by
  have h1 := of_swapSlots (k := k) (κ := colourKinds p) (strandTripod a a c) ()
    (by decide : (0 : Fin 3) ≠ 1)
  rw [of_iso (iso_strandTripod_swapSlots a c)] at h1
  have h2 : (2 : k) • of k (colourKinds p) (strandTripod a a c) = 0 := by
    rw [two_smul]
    exact (congrArg (· + of k (colourKinds p) (strandTripod a a c)) h1).trans (neg_add_cancel _)
  rw [← one_smul k (of k (colourKinds p) (strandTripod a a c)), ← invOf_mul_self (2 : k),
    mul_smul, h2, smul_zero]

/-- The edge of a tripod to which a half-edge belongs, named by its leg. -/
def strandTripodEdge : HalfEdge Unit (Fin 3) → Fin 3
  | Sum.inl (_, i) => i
  | Sum.inr i => i

theorem strandTripodEdge_surjective : Function.Surjective strandTripodEdge := by decide

theorem strandTripodEdge_eq_iff : ∀ x y : HalfEdge Unit (Fin 3),
    strandTripodEdge x = strandTripodEdge y ↔
      y = x ∨ y = (strandTripod (0 : Colour 3) 1 2).graph.pair x := by
  change ∀ x y : HalfEdge Unit (Fin 3), strandTripodEdge x = strandTripodEdge y ↔
    y = x ∨ y = ((Equiv.sumCongr (Equiv.punitProd (Fin 3)) (Equiv.punitProd (Fin 3)).symm).trans
      (Equiv.sumComm _ _)) x
  decide

/-- The factor of the colour `s` in the state sum that tells the tripod with three legs of
different colours from zero: `1` on the list of one leg carrying the index `s`, and `0` on every
other list. -/
def singleIndex (s : Fin 3) (l : List (Fin 3)) : ℤ :=
  if l = [s] then 1 else 0

theorem so3Sum_strandTripod : (strandTripod (0 : Colour 3) 1 2).so3Sum singleIndex = 1 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ _ strandTripodEdge strandTripodEdge_surjective
    strandTripodEdge_eq_iff]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- Over a nontrivial ring the tripod with legs of three different colours is not zero: the
state sum of the alternating tensor on three indices, with the leg of the colour `s` carrying the
index `s`, takes the value `1` on it. -/
theorem of_strandTripod_ne_zero [Nontrivial k] :
    of k (colourKinds 3) (strandTripod (0 : Colour 3) 1 2) ≠ 0 := by
  intro h
  have h1 := so3Lift_of k (colourKinds 3) (fun s l => ((singleIndex s l : ℤ) : k))
    (fun s => by unfold colourKinds; decide)
    (fun s l l' hl => by
      have hl' : l = [s] ↔ l' = [s] :=
        ⟨fun e => List.perm_singleton.mp (e ▸ hl.symm), fun e => List.perm_singleton.mp (e ▸ hl)⟩
      unfold singleIndex
      rw [if_congr hl' rfl rfl])
    (fun s hs => absurd hs (by unfold colourKinds; decide)) (strandTripod (0 : Colour 3) 1 2)
  rw [h, map_zero, TangleDiagram.so3Sum_intCast, so3Sum_strandTripod, Int.cast_one] at h1
  exact zero_ne_one h1

end colouredOpenAlgebra

end Jacobi

end
