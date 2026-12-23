/-
The signed pentagon maps and the signed hexagon homotopy of a commutation of two adjacent columns
of a grid diagram.
-/
import Canon.Lemmas.Grid.CommutationSigned
import Canon.Lemmas.Grid.WeightedChainOp

/-!
# The signed pentagon maps and the signed hexagon homotopy

Let `G` be a grid diagram, `i` and `j` adjacent columns with `j` to the right of `i`, `ra` and
`rb` two different rows, `S` a function giving a sign to every empty rectangle that can serve
over the ring `k` (`Grid.IsSignFunction`), and `B` a set of columns: the rectangles, pentagons
and hexagons counted below are those whose 2-chain contains no `X` of a column of `B`.  For `B`
the set of all columns the count of rectangles `G.rectOp k S B` is the differential of the
associated graded complex, for `B` empty it counts all empty rectangles.

On the cells of `G`:

* `Grid.Diagram.swapBoundary`: the count of rectangles of the commuted diagram (rectangles
  counted with their two columns exchanged);
* `Grid.Diagram.pentOp`, `Grid.Diagram.pentOp'`: the signed pentagon maps through the bottoms of
  the rows `ra` and `rb`; `Grid.Diagram.hexOp`: the signed hexagon map;
* `Grid.Diagram.swapBoundary_comp_pentOp`, `Grid.Diagram.rectOp_comp_pentOp'`: the pentagon maps
  anticommute with the counts of rectangles;
* `Grid.Diagram.pentOp'_comp_pentOp`: the composite of the two pentagon maps is the identity plus
  the commutator of the count of rectangles with the hexagon map.

Between `G` and the commuted diagram `G'`:

* `Grid.Diagram.commPent`, `Grid.Diagram.commPent'`: the pentagon maps followed, resp. preceded,
  by the exchange of the two variables;
* `Grid.Diagram.rectOp_comp_commPent`, `Grid.Diagram.rectOp_comp_commPent'`: they anticommute
  with the counts of rectangles of the two diagrams;
* `Grid.Diagram.commPent'_comp_commPent`, `Grid.Diagram.commPent_comp_commPent'`: both composites
  are the identity plus the commutator of the count of rectangles with a hexagon map;
* `Grid.Diagram.commPent_comp_mulVar`: the first of them carries the variable of a column to the
  variable of the column that holds its decorations.
-/

namespace Grid

namespace Diagram

open MonomialGenerators

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
  (B : Finset (Fin n)) (i j : Fin n)

/-- The count of rectangles of the diagram with the columns `i` and `j` exchanged, written on
the cells of `G`: the signed count of the empty rectangles whose 2-chain, with the two columns
exchanged, contains no `X` of a column of `B`. -/
noncomputable def swapBoundary :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  G.weightedChainOp k B (fun r => (((S r : ℤˣ) : ℤ) : k)) (fun _ => True) (swapChain i j)

/-- The signed pentagon map through the bottom of the row `ra`, from the complex of `G` to the
complex of the commuted diagram written on the cells of `G`: a rectangle with its right side on
the circle `j` is counted with its sign, one with its left side on it with the opposite sign. -/
noncomputable def pentOp (ra : Fin n) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  G.weightedChainOp k B (fun r => ((-(sideSign j r.rect * ((S r : ℤˣ) : ℤ)) : ℤ) : k))
    (PentCond j ra) (pentChain j i ra)

/-- The signed pentagon map of the opposite direction, through the bottom of the row `rb`: a
rectangle with its left side on the circle `j` is counted with its sign, one with its right side
on it with the opposite sign. -/
noncomputable def pentOp' (rb : Fin n) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  G.weightedChainOp k B (fun r => ((sideSign j r.rect * ((S r : ℤˣ) : ℤ) : ℤ) : k))
    (PentCond j rb) (pentChain i j rb)

/-- The signed hexagon map: every hexagon is counted with the sign of its rectangle. -/
noncomputable def hexOp (ra rb : Fin n) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  G.weightedChainOp k B (fun r => (((S r : ℤˣ) : ℤ) : k)) (HexCond j ra rb) (hexChain i j ra rb)

variable {k S B i j}

omit G in
/-- Signs that can serve over `k` can serve in the free module on the generators. -/
theorem add_self_or_signAssignment_of_isSignFunction (hS : IsSignFunction k S) :
    (∀ m : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k, m + m = 0) ∨
      ∃ T : SignAssignment n, T.sign = S := by
  rcases hS with h2 | hT
  · exact Or.inl fun m => by rw [← two_smul k m, h2, zero_smul]
  · exact Or.inr hT

/-- **The signed pentagon map anticommutes with the counts of rectangles.** -/
theorem swapBoundary_comp_pentOp (hS : IsSignFunction k S) (hij : (i : ℕ) + 1 = j)
    (ra : Fin n) :
    G.swapBoundary k S B i j ∘ₗ G.pentOp k S B i j ra +
      G.pentOp k S B i j ra ∘ₗ G.rectOp k S B = 0 := by
  refine lhom_ext_single_one fun x m => ?_
  unfold swapBoundary pentOp rectOp
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    G.weightedChainOp_weightedChainOp_single _ _ _ _ _ _ _
      (fun r _ p => pentChain_nonneg j i ra r p) (fun r _ p => swapChain_nonneg i j r p),
    G.weightedChainOp_weightedChainOp_single _ _ _ _ _ _ _
      (fun r _ p => r.chain_nonneg p) (fun r _ p => pentChain_nonneg j i ra r p)]
  have key := sum_pent_terms_signed S (add_self_or_signAssignment_of_isSignFunction hS) hij ra
    (fun C z => -G.chainTermOn k B m C z) x
  simp only [smul_add, smul_ite, smul_zero, smul_neg, ← neg_smul, smul_smul,
    Finset.sum_add_distrib] at key
  simp only [and_true, true_and, ← Int.cast_mul, Int.cast_smul_eq_zsmul]
  rw [add_comm]
  convert key using 6 <;> (simp only [Units.val_mul]; ring)

/-- **The signed pentagon map of the opposite direction anticommutes with the counts of
rectangles.** -/
theorem rectOp_comp_pentOp' (hS : IsSignFunction k S) (hij : (i : ℕ) + 1 = j) (rb : Fin n) :
    G.rectOp k S B ∘ₗ G.pentOp' k S B i j rb +
      G.pentOp' k S B i j rb ∘ₗ G.swapBoundary k S B i j = 0 := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  refine lhom_ext_single_one fun x m => ?_
  unfold swapBoundary pentOp' rectOp
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    G.weightedChainOp_weightedChainOp_single _ _ _ _ _ _ _
      (fun r _ p => pentChain_nonneg i j rb r p) (fun r _ p => r.chain_nonneg p),
    G.weightedChainOp_weightedChainOp_single _ _ _ _ _ _ _
      (fun r _ p => swapChain_nonneg i j r p) (fun r _ p => pentChain_nonneg i j rb r p)]
  have key := sum_pent_terms_signed S (add_self_or_signAssignment_of_isSignFunction hS) hij rb
    (fun C z => G.chainTermOn k B m (fun p => C (Equiv.swap i j p.1, p.2)) z) x
  have e1 : ∀ r₁ r₂ : RectB n,
      (fun p : Fin n × Fin n => (r₁.chain + pentChain j i rb r₂) (Equiv.swap i j p.1, p.2)) =
        swapChain i j r₁ + pentChain i j rb r₂ := by
    intro r₁ r₂
    funext p
    rw [Pi.add_apply, Pi.add_apply, pentChain_swap hne]
    rfl
  have e2 : ∀ r₁ r₂ : RectB n,
      (fun p : Fin n × Fin n =>
        (pentChain j i rb r₁ + swapChain i j r₂) (Equiv.swap i j p.1, p.2)) =
        pentChain i j rb r₁ + r₂.chain := by
    intro r₁ r₂
    funext p
    rw [Pi.add_apply, Pi.add_apply, pentChain_swap hne]
    simp only [swapChain, Equiv.swap_apply_self]
  simp only [e1, e2, smul_add, smul_ite, smul_zero, smul_smul, Finset.sum_add_distrib] at key
  simp only [and_true, true_and, ← Int.cast_mul, Int.cast_smul_eq_zsmul]
  rw [add_comm]
  convert key using 6 <;> (simp only [Units.val_mul]; ring)

/-- The 2-chain made of the column `i` in the rows from `ra` to `rb` and of the column `j` in
the rows from `rb` to `ra` contains no decoration when those of the column `j` lie in the rows
from `ra` to `rb` and those of the column `i` in the rows from `rb` to `ra`: its term is the
generator itself. -/
theorem chainTermOn_vAnnulus_add_colShift (hij : (i : ℕ) + 1 = j) {ra rb : Fin n}
    (hab : ra ≠ rb) (hOj : InArc ra rb (G.O j)) (hXj : InArc ra rb (G.X j))
    (hOi : InArc rb ra (G.O i)) (hXi : InArc rb ra (G.X i)) (m : Fin n → ℕ)
    (x : Equiv.Perm (Fin n)) :
    G.chainTermOn k B m (vAnnulus i j + colShift i j rb ra) x = Finsupp.single (x, m) 1 := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hC : ∀ c h : Fin n, (vAnnulus i j + colShift i j rb ra) (c, h) =
      if c = i then arcInd ra rb h else if c = j then arcInd rb ra h else 0 := by
    intro c h
    have hcomp := arcInd_compl hab h
    have hv : vAnnulus i j (c, h) = if c = i then 1 else 0 := by
      unfold vAnnulus
      simp only [InArc, Fin.lt_def, Fin.le_def]
      by_cases hci : c = i
      · rw [if_pos hci, if_pos (by rw [hci]; omega)]
      · rw [if_neg hci, if_neg (by
          have : (c : ℕ) ≠ i := fun h => hci (Fin.ext h)
          omega)]
    rw [Pi.add_apply, hv]
    simp only [colShift]
    split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) hne | linarith
  have hz : ∀ c, (vAnnulus i j + colShift i j rb ra) (c, G.X c) = 0 ∧
      (vAnnulus i j + colShift i j rb ra) (c, G.O c) = 0 := by
    intro c
    rw [hC, hC]
    by_cases hci : c = i
    · rw [if_pos hci, if_pos hci, hci]
      have h1 := (inArc_compl hab).1 hXi
      have h2 := (inArc_compl hab).1 hOi
      simp only [arcInd, if_neg h1, if_neg h2, and_self]
    · by_cases hcj : c = j
      · rw [if_neg hci, if_pos hcj, if_neg hci, if_pos hcj, hcj]
        have h1 := (inArc_compl hab.symm).1 hXj
        have h2 := (inArc_compl hab.symm).1 hOj
        simp only [arcInd, if_neg h1, if_neg h2, and_self]
      · rw [if_neg hci, if_neg hcj, if_neg hci, if_neg hcj]
        exact ⟨rfl, rfl⟩
  unfold chainTermOn
  rw [if_pos fun c _ => (hz c).1]
  congr 2
  funext c
  change m c + ((vAnnulus i j + colShift i j rb ra) (c, G.O c)).toNat = m c
  rw [(hz c).2]
  rfl

/-- **The signed hexagon homotopy.**  If the decorations of the column `j` lie in the rows from
`ra` to `rb` and those of the column `i` in the rows from `rb` to `ra`, the signed pentagon map
through the bottom of the row `ra` followed by the signed pentagon map of the opposite direction
through the bottom of the row `rb` is the identity plus the commutator of the count of
rectangles with the signed hexagon map. -/
theorem pentOp'_comp_pentOp (hS : IsSignFunction k S) (hij : (i : ℕ) + 1 = j) {ra rb : Fin n}
    (hab : ra ≠ rb) (hOj : InArc ra rb (G.O j)) (hXj : InArc ra rb (G.X j))
    (hOi : InArc rb ra (G.O i)) (hXi : InArc rb ra (G.X i)) :
    G.pentOp' k S B i j rb ∘ₗ G.pentOp k S B i j ra =
      LinearMap.id + (G.rectOp k S B ∘ₗ G.hexOp k S B i j ra rb +
        G.hexOp k S B i j ra rb ∘ₗ G.rectOp k S B) := by
  refine lhom_ext_single_one fun x m => ?_
  unfold pentOp pentOp' hexOp rectOp
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.id_apply,
    G.weightedChainOp_weightedChainOp_single _ _ _ _ _ _ _
      (fun r _ p => pentChain_nonneg j i ra r p) (fun r _ p => pentChain_nonneg i j rb r p),
    G.weightedChainOp_weightedChainOp_single _ _ _ _ _ _ _
      (fun r hr p => hexChain_nonneg hij ra rb r hr p) (fun r _ p => r.chain_nonneg p),
    G.weightedChainOp_weightedChainOp_single _ _ _ _ _ _ _
      (fun r _ p => r.chain_nonneg p) (fun r hr p => hexChain_nonneg hij ra rb r hr p)]
  have key := sum_hex_terms_signed S (add_self_or_signAssignment_of_isSignFunction hS) hij hab
    (fun C z => G.chainTermOn k B m C z) x
  rw [G.chainTermOn_vAnnulus_add_colShift hij hab hOj hXj hOi hXi] at key
  simp only [smul_add, smul_ite, smul_zero, smul_smul, Finset.sum_add_distrib] at key
  simp only [and_true, true_and, ← Int.cast_mul, Int.cast_smul_eq_zsmul]
  have hneg : ∀ (a b c s p : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k),
      a + b + c = -s → p = -c → p = s + (b + a) := by
    intro a b c s p h hp
    have hc : c = -s - a - b := by rw [← h]; abel
    rw [hp, hc]
    abel
  refine hneg _ _ _ _ _ key ?_
  simp only [← Finset.sum_neg_distrib, neg_ite, neg_zero, ← neg_smul]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  congr 2
  simp only [Units.val_mul]
  ring

/-! ### Transport to the commuted diagram -/

section Transport

variable {G} {G' : Diagram n}

/-- The exchange of two columns, applied twice to a set of columns, gives the set back. -/
theorem map_swap_map_swap (B : Finset (Fin n)) (i j : Fin n) :
    (B.map (Equiv.swap i j).toEmbedding).map (Equiv.swap i j).toEmbedding = B := by
  ext c
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, exists_exists_and_eq_and,
    Equiv.swap_apply_self, exists_eq_right]

/-- For the diagram `G'` with the columns `i` and `j` of `G` exchanged, the weighted operator
counting the empty rectangles with prescribed 2-chains is the operator of `G` counting them with
the two columns of the 2-chains exchanged, conjugated by the exchange of the two variables; the
columns whose `X` is excluded are exchanged as well. -/
theorem weightedChainOp_of_mul_swap (hO : G'.O = G.O * Equiv.swap i j)
    (hX : G'.X = G.X * Equiv.swap i j) (B : Finset (Fin n)) (w : EmptyRectB n → k)
    (cond : RectB n → Prop) [DecidablePred cond] (ch : RectB n → Fin n × Fin n → ℤ) :
    G'.weightedChainOp k (B.map (Equiv.swap i j).toEmbedding) w cond ch =
      relabelVar k (Equiv.swap i j) ∘ₗ
        G.weightedChainOp k B w cond (fun r p => ch r (Equiv.swap i j p.1, p.2)) ∘ₗ
          relabelVar k (Equiv.swap i j) := by
  have h := weightedChainOp_of_mul (k := k) hO hX (B.map (Equiv.swap i j).toEmbedding) w cond ch
  rwa [Equiv.swap_inv, map_swap_map_swap] at h

/-- **The count of rectangles of the diagram with two columns exchanged**: it is the count of
rectangles of the commuted diagram written on the cells of `G`, conjugated by the exchange of
the two variables. -/
theorem rectOp_of_mul_swap (hO : G'.O = G.O * Equiv.swap i j)
    (hX : G'.X = G.X * Equiv.swap i j) (S : EmptyRectB n → ℤˣ) (B : Finset (Fin n)) :
    G'.rectOp k S (B.map (Equiv.swap i j).toEmbedding) =
      relabelVar k (Equiv.swap i j) ∘ₗ G.swapBoundary k S B i j ∘ₗ
        relabelVar k (Equiv.swap i j) := by
  rw [rectOp, weightedChainOp_of_mul_swap hO hX]
  rfl

variable (G k)

/-- The signed pentagon map of a commutation of the columns `i` and `j`, from the complex of `G`
to the complex of the commuted diagram: pentagons through the bottom of the row `ra`, then the
exchange of the two variables. -/
noncomputable def commPent (S : EmptyRectB n → ℤˣ) (B : Finset (Fin n)) (i j ra : Fin n) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  relabelVar k (Equiv.swap i j) ∘ₗ G.pentOp k S B i j ra

/-- The signed pentagon map of the opposite direction, from the complex of the commuted diagram
to the complex of `G`: the exchange of the two variables, then pentagons through the bottom of
the row `rb`. -/
noncomputable def commPent' (S : EmptyRectB n → ℤˣ) (B : Finset (Fin n)) (i j rb : Fin n) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  G.pentOp' k S B i j rb ∘ₗ relabelVar k (Equiv.swap i j)

variable {G k}

/-- The relabelling along an exchange of two columns, applied twice, does nothing. -/
theorem relabelVar_swap_apply_apply (i j : Fin n)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    relabelVar k (Equiv.swap i j) (relabelVar k (Equiv.swap i j) v) = v :=
  LinearMap.congr_fun (relabelVar_swap_comp (k := k) i j) v

/-- **The signed pentagon map anticommutes with the counts of rectangles** of the two
diagrams. -/
theorem rectOp_comp_commPent (hS : IsSignFunction k S) (hij : (i : ℕ) + 1 = j)
    (hO : G'.O = G.O * Equiv.swap i j) (hX : G'.X = G.X * Equiv.swap i j) (ra : Fin n) :
    G'.rectOp k S (B.map (Equiv.swap i j).toEmbedding) ∘ₗ G.commPent k S B i j ra +
      G.commPent k S B i j ra ∘ₗ G.rectOp k S B = 0 := by
  refine LinearMap.ext fun v => ?_
  have h := LinearMap.congr_fun (G.swapBoundary_comp_pentOp (B := B) hS hij ra) v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  simp only [rectOp_of_mul_swap hO hX, commPent, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, relabelVar_swap_apply_apply]
  rw [← map_add, h, map_zero]

/-- **The signed pentagon map of the opposite direction anticommutes with the counts of
rectangles** of the two diagrams. -/
theorem rectOp_comp_commPent' (hS : IsSignFunction k S) (hij : (i : ℕ) + 1 = j)
    (hO : G'.O = G.O * Equiv.swap i j) (hX : G'.X = G.X * Equiv.swap i j) (rb : Fin n) :
    G.rectOp k S B ∘ₗ G.commPent' k S B i j rb +
      G.commPent' k S B i j rb ∘ₗ G'.rectOp k S (B.map (Equiv.swap i j).toEmbedding) = 0 := by
  refine LinearMap.ext fun v => ?_
  have h := LinearMap.congr_fun (G.rectOp_comp_pentOp' (B := B) hS hij rb)
    (relabelVar k (Equiv.swap i j) v)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  simp only [rectOp_of_mul_swap hO hX, commPent', LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, relabelVar_swap_apply_apply]
  exact h

/-- **The signed hexagon homotopy on `G`.**  The signed pentagon map followed by the signed
pentagon map of the opposite direction is the identity plus the commutator of the count of
rectangles of `G` with the signed hexagon map. -/
theorem commPent'_comp_commPent (hS : IsSignFunction k S) (hij : (i : ℕ) + 1 = j)
    {ra rb : Fin n} (hab : ra ≠ rb) (hOj : InArc ra rb (G.O j)) (hXj : InArc ra rb (G.X j))
    (hOi : InArc rb ra (G.O i)) (hXi : InArc rb ra (G.X i)) :
    G.commPent' k S B i j rb ∘ₗ G.commPent k S B i j ra =
      LinearMap.id + (G.rectOp k S B ∘ₗ G.hexOp k S B i j ra rb +
        G.hexOp k S B i j ra rb ∘ₗ G.rectOp k S B) := by
  rw [← G.pentOp'_comp_pentOp hS hij hab hOj hXj hOi hXi]
  refine LinearMap.ext fun v => ?_
  simp only [commPent, commPent', LinearMap.comp_apply, relabelVar_swap_apply_apply]

/-- The signed pentagon map of the commuted diagram through the bottom of the row `rb` is the
opposite of the signed pentagon map of the opposite direction of `G`. -/
theorem commPent_of_mul_swap (hij : (i : ℕ) + 1 = j) (hO : G'.O = G.O * Equiv.swap i j)
    (hX : G'.X = G.X * Equiv.swap i j) (S : EmptyRectB n → ℤˣ) (B : Finset (Fin n))
    (rb : Fin n) :
    G'.commPent k S (B.map (Equiv.swap i j).toEmbedding) i j rb = -G.commPent' k S B i j rb := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hw : (fun r : EmptyRectB n => ((-(sideSign j r.rect * ((S r : ℤˣ) : ℤ)) : ℤ) : k)) =
      fun r => -((sideSign j r.rect * ((S r : ℤˣ) : ℤ) : ℤ) : k) := by
    funext r
    rw [Int.cast_neg]
  have hch : (fun (r : RectB n) (p : Fin n × Fin n) =>
      pentChain j i rb r (Equiv.swap i j p.1, p.2)) = pentChain i j rb := by
    funext r p
    exact pentChain_swap hne rb r p
  refine LinearMap.ext fun v => ?_
  simp only [commPent, commPent', pentOp, pentOp', weightedChainOp_of_mul_swap hO hX, hch, hw,
    weightedChainOp_neg, LinearMap.comp_apply, LinearMap.neg_apply, relabelVar_swap_apply_apply]

/-- The signed pentagon map of the opposite direction of the commuted diagram through the bottom
of the row `ra` is the opposite of the signed pentagon map of `G`. -/
theorem commPent'_of_mul_swap (hij : (i : ℕ) + 1 = j) (hO : G'.O = G.O * Equiv.swap i j)
    (hX : G'.X = G.X * Equiv.swap i j) (S : EmptyRectB n → ℤˣ) (B : Finset (Fin n))
    (ra : Fin n) :
    G'.commPent' k S (B.map (Equiv.swap i j).toEmbedding) i j ra = -G.commPent k S B i j ra := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hw : (fun r : EmptyRectB n => ((-(sideSign j r.rect * ((S r : ℤˣ) : ℤ)) : ℤ) : k)) =
      fun r => -((sideSign j r.rect * ((S r : ℤˣ) : ℤ) : ℤ) : k) := by
    funext r
    rw [Int.cast_neg]
  have hch : (fun (r : RectB n) (p : Fin n × Fin n) =>
      pentChain i j ra r (Equiv.swap i j p.1, p.2)) = pentChain j i ra := by
    funext r p
    have h := pentChain_swap hne.symm ra r p
    rwa [Equiv.swap_comm] at h
  refine LinearMap.ext fun v => ?_
  simp only [commPent, commPent', pentOp, pentOp', weightedChainOp_of_mul_swap hO hX, hch, hw,
    weightedChainOp_neg, LinearMap.comp_apply, LinearMap.neg_apply, relabelVar_swap_apply_apply,
    map_neg, neg_neg]

/-- **The signed hexagon homotopy on the commuted diagram.**  The signed pentagon map of the
opposite direction followed by the signed pentagon map is the identity plus the commutator of
the count of rectangles of the commuted diagram with its signed hexagon map. -/
theorem commPent_comp_commPent' (hS : IsSignFunction k S) (hij : (i : ℕ) + 1 = j)
    (hO : G'.O = G.O * Equiv.swap i j) (hX : G'.X = G.X * Equiv.swap i j) {ra rb : Fin n}
    (hab : ra ≠ rb) (hOj : InArc ra rb (G.O j)) (hXj : InArc ra rb (G.X j))
    (hOi : InArc rb ra (G.O i)) (hXi : InArc rb ra (G.X i)) :
    G.commPent k S B i j ra ∘ₗ G.commPent' k S B i j rb =
      LinearMap.id +
        (G'.rectOp k S (B.map (Equiv.swap i j).toEmbedding) ∘ₗ
            G'.hexOp k S (B.map (Equiv.swap i j).toEmbedding) i j rb ra +
          G'.hexOp k S (B.map (Equiv.swap i j).toEmbedding) i j rb ra ∘ₗ
            G'.rectOp k S (B.map (Equiv.swap i j).toEmbedding)) := by
  have hj : ∀ {p q : Equiv.Perm (Fin n)}, q = p * Equiv.swap i j → q j = p i ∧ q i = p j := by
    intro p q h
    rw [h]
    simp
  have h := commPent'_comp_commPent (G := G') (B := B.map (Equiv.swap i j).toEmbedding) hS hij
    hab.symm (by rw [(hj hO).1]; exact hOi) (by rw [(hj hX).1]; exact hXi)
    (by rw [(hj hO).2]; exact hOj) (by rw [(hj hX).2]; exact hXj)
  rw [commPent_of_mul_swap hij hO hX, commPent'_of_mul_swap hij hO hX] at h
  rw [← h]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, neg_neg]

/-- The signed pentagon map carries the multiplication by the variable `U_l` of `G`, where `l`
is the column of `G` whose decorations are in the column `c` of the commuted diagram, to the
multiplication by `U_c`. -/
theorem commPent_comp_mulVar (S : EmptyRectB n → ℤˣ) (B : Finset (Fin n)) (ra l : Fin n) :
    G.commPent k S B i j ra ∘ₗ mulVar k (Equiv.Perm (Fin n)) (Equiv.swap i j l) =
      mulVar k (Equiv.Perm (Fin n)) l ∘ₗ G.commPent k S B i j ra :=
  relabelVar_comp_comp_mulVar (Equiv.swap i j)
    (fun l => G.mulVar_comp_weightedChainOp _ _ _ _ l) l

open Finset in
/-- The value of the signed pentagon map on a generator: the signed sum of the generators of the
commuted diagram that the pentagons without `X` of a column of `B` assign to it. -/
theorem commPent_single (S : EmptyRectB n → ℤˣ) (B : Finset (Fin n)) (ra : Fin n)
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    G.commPent k S B i j ra (Finsupp.single (x, m) 1) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        if PentCond j ra r.rect ∧ ∀ c ∈ B, pentChain j i ra r.rect (c, G.X c) = 0 then
          Finsupp.single
            (r.tgt, (m + G.chainExponent (pentChain j i ra r.rect)) ∘ Equiv.swap i j)
            ((-(sideSign j r.rect * ((S r : ℤˣ) : ℤ)) : ℤ) : k)
        else 0 := by
  rw [commPent, LinearMap.comp_apply, pentOp, weightedChainOp_single, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold chainTermOn
  by_cases h1 : PentCond j ra r.rect
  · by_cases h2 : ∀ c ∈ B, pentChain j i ra r.rect (c, G.X c) = 0
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, map_smul, relabelVar_single,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [if_pos h1, if_neg h2, if_neg fun h => h2 h.2, smul_zero, map_zero]
  · rw [if_neg h1, if_neg fun h => h1 h.1, map_zero]

end Transport

end Diagram

end Grid
