/-
The sl(n) homology of a closed braid as the homology of a cube of trace quotients.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFlip
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComparisonCube
import Canon.Lemmas.KhovanovRozansky.Rasmussen.RowTowers

/-!
# The cube of trace quotients of a closed braid

At a resolution of a braid word we put the part of one degree of the trace quotient of the word of
its thick edges, on an edge of the cube the signed map of trace quotients of the appearing or
disappearing thick edge.  The homology of this cube is the `sl(n)` homology of the closed braid.

* `GlFoam.Vinyl.vertexWord`, `GlFoam.Vinyl.vertexFlip`: the words and the maps of one change.
* `GlFoam.Vinyl.vertexPart`, `GlFoam.Vinyl.edgeTrace`: the spaces and the maps of the cube.
* `GlFoam.Vinyl.nonempty_linkHomology_linearEquiv_traceCube`: the comparison.
-/

set_option maxSynthPendingDepth 3

open MvPolynomial Soergel.BimoduleComplex KhovanovRozansky

namespace GlFoam

namespace Vinyl

variable {m : ℕ}

/-! ### Equal lists of letters -/

/-- Two identifications along equal words compose to one. -/
theorem wordCast_wordCast {v v' v'' : List ℕ} (h : v = v') (h' : v' = v'')
    (x : bottSamelson m v) : wordCast h' (wordCast h x) = wordCast (h.trans h') x := by
  subst h
  subst h'
  rfl

/-- An identification along equal words keeps the degree. -/
theorem wordCast_mem_homogeneousPart {v v' : List ℕ} (h : v = v') {d : ℤ}
    {x : bottSamelson m v} (hx : x ∈ homogeneousPart v d) :
    wordCast h x ∈ homogeneousPart v' d := by
  subst h
  exact hx

variable (n : ℕ) (w : List (Fin (m - 1) × Bool))

/-! ### The cube -/

/-- The word of the thick edges of a resolution. -/
abbrev vertexWord (ε : Fin w.length → Bool) : List ℕ :=
  resolvedWord (Rasmussen.resolved w ε)

/-- Changing one letter of a resolved word is resolving it the other way there. -/
theorem flipLetter_resolved (ε : Fin w.length → Bool) (j : Fin w.length) :
    flipLetter (Rasmussen.resolved w ε) j =
      Rasmussen.resolved w (Function.update ε j (!ε j)) := by
  obtain ⟨r₁, r₂, hr, hs⟩ := Rasmussen.exists_resolved_update_eq w ε j
  have h := hs (ε j)
  rw [Function.update_eq_self] at h
  rw [h, hs, ← hr, flipLetter_append]

/-- The map of bimodules of the change of the resolution of one letter. -/
noncomputable def vertexFlip (ε : Fin w.length → Bool) (j : Fin w.length) :
    bottSamelson m (vertexWord w ε) →ₗ[Sides m]
      bottSamelson m (vertexWord w (Function.update ε j (!ε j))) :=
  (wordCast (congrArg resolvedWord (flipLetter_resolved w ε j))).toLinearMap.comp
    (flipMap (Rasmussen.resolved w ε) j)

/-- The space of a resolution in the cube of the shift `c`. -/
noncomputable def vertexPart (c : ℤ) (ε : Fin w.length → Bool) :
    Submodule ℚ (traceQuotient n (bottSamelson m (vertexWord w ε))) :=
  tracePart n (vertexWord w ε) (c + Rasmussen.cubeDegree w ε)

/-- The maps of the cube: the map of the changed letter, with the sign of the thick edges before
it, from the first resolution of the letter to the second. -/
noncomputable def edgeTrace (u v : Fin w.length → Bool) :
    traceQuotient n (bottSamelson m (vertexWord w u)) →ₗ[ℚ]
      traceQuotient n (bottSamelson m (vertexWord w v)) :=
  ∑ j : Fin w.length,
    if h : u j = (w.get j).2 ∧ Function.update u j (!u j) = v then
      ((-1 : ℤ) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ v l = true).card) •
        (traceMap n ((wordCast (congrArg (vertexWord w) h.2)).toLinearMap.comp
          (vertexFlip w u j))).restrictScalars ℚ
    else 0

/-- Changing a letter from its first resolution to the second raises the degree by one. -/
theorem cubeDegree_update {u : Fin w.length → Bool} {j : Fin w.length}
    (hu : u j = (w.get j).2) :
    Rasmussen.cubeDegree w (Function.update u j (!u j)) = Rasmussen.cubeDegree w u + 1 := by
  unfold Rasmussen.cubeDegree
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _
    (Finset.mem_univ j), Function.update_self, Finset.sum_congr rfl fun l hl => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)], hu]
  cases (w.get j).2 <;> simp
  ring

/-- The maps of the cube keep the parts of one shift. -/
theorem edgeTrace_mem (c : ℤ) (u v : Fin w.length → Bool)
    {x : traceQuotient n (bottSamelson m (vertexWord w u))} (hx : x ∈ vertexPart n w c u) :
    edgeTrace n w u v x ∈ vertexPart n w c v := by
  rw [edgeTrace, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  split_ifs with h
  · obtain ⟨hu, rfl⟩ := h
    rw [LinearMap.smul_apply]
    refine Submodule.smul_of_tower_mem _ _ ?_
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨⟨_, map_mem_invariants _ y.2⟩, ?_, (traceMap_mk _ _ y).symm⟩
    show _ ∈ homogeneousPart _ _
    rw [cubeDegree_update w hu, ← add_assoc, add_right_comm _ (1 : ℤ)]
    exact wordCast_mem_homogeneousPart (rfl : vertexWord w (Function.update u j (!u j)) = _)
      (wordCast_mem_homogeneousPart (congrArg resolvedWord (flipLetter_resolved w u j))
      (flipMap_mem_homogeneousPart _ _
        (by rw [Rasmussen.length_resolved]; exact j.isLt) hy))
  · exact zero_mem _

/-- The maps of the cube between the spaces of the resolutions. -/
noncomputable def cubeEdge (c : ℤ) (u v : Fin w.length → Bool) :
    vertexPart n w c u →ₗ[ℚ] vertexPart n w c v :=
  (edgeTrace n w u v).restrict fun _ => edgeTrace_mem n w c u v

/-- On the towers of the two lists that differ at one letter the map of an edge is the map of the
changed letter. -/
private theorem exists_split_edge (v : Fin w.length → Bool) (j : Fin w.length) {b : Bool}
    (hb : (w.get j).2 = b) {r₁ r₂ ru rv : List (Fin (m - 1) × Bool)} {k : ℕ}
    (hk : r₁.length = k) (hkj : k = (j : ℕ)) (hu : r₁ ++ ((w.get j).1, b) :: r₂ = ru)
    (hv : r₁ ++ ((w.get j).1, !b) :: r₂ = rv) (hrv : rv = Rasmussen.resolved w v)
    (hfl : flipLetter ru k = rv) (a : (resolvedTower ru).carrier) :
    ∃ a' : (resolvedTower rv).carrier,
      (∀ p, a ∈ (resolvedTower ru).piece p 0 → a' ∈ (resolvedTower rv).piece (p + 1) 0) ∧
      ((∀ s, (resolvedTower ru).theta s a = 0) → ∀ s, (resolvedTower rv).theta s a' = 0) ∧
      Rasmussen.towerClass n w v rv a' = Rasmussen.edgeMap n w v j
        (Rasmussen.towerClass n w (Function.update v j (w.get j).2) ru a) ∧
      towerEquiv (wideLetters rv) a' = wordCast (congrArg resolvedWord hfl)
        (flipMap ru k (towerEquiv (wideLetters ru) a)) := by
  subst hu hv hk
  cases b
  · refine ⟨resolvedUnit (w.get j).1 r₂ r₁ a, fun p hp => resolvedUnit_mem_piece _ r₁ r₂ p _ hp,
      (isBimodLinear_resolvedUnit _ r₁ r₂).theta_eq_zero,
      Rasmussen.towerClass_resolvedUnit n w j hb hkj hrv a, ?_⟩
    rw [flipMap_towerEquiv_unit, wordCast_wordCast]
    exact (wordCast_rfl _).symm
  · refine ⟨resolvedCounit (w.get j).1 r₂ r₁ a, fun p hp => resolvedCounit_mem_piece _ r₁ r₂ p _ hp,
      (isBimodLinear_resolvedCounit _ r₁ r₂).theta_eq_zero,
      Rasmussen.towerClass_resolvedCounit n w j hb hrv a, ?_⟩
    rw [flipMap_towerEquiv_counit, wordCast_wordCast]
    exact (wordCast_rfl _).symm

/-- On the towers the map of an edge is the map of the changed letter. -/
theorem exists_tower_edge (v : Fin w.length → Bool) (j : Fin w.length)
    (hv : v j = !(w.get j).2)
    (h : Function.update (Function.update v j (w.get j).2) j
      (!(Function.update v j (w.get j).2 j)) = v)
    (a : (resolvedTower (Rasmussen.resolved w (Function.update v j (w.get j).2))).carrier) :
    ∃ a' : (resolvedTower (Rasmussen.resolved w v)).carrier,
      (∀ p, a ∈ (resolvedTower _).piece p 0 → a' ∈ (resolvedTower _).piece (p + 1) 0) ∧
      ((∀ s, (resolvedTower _).theta s a = 0) → ∀ s, (resolvedTower _).theta s a' = 0) ∧
      Rasmussen.towerClass n w v _ a' =
        Rasmussen.edgeMap n w v j (Rasmussen.towerClass n w _ _ a) ∧
      towerEquiv (wideLetters (Rasmussen.resolved w v)) a' =
        wordCast (congrArg (vertexWord w) h) (vertexFlip w _ j (towerEquiv _ a)) := by
  obtain ⟨r₁, r₂, hr, hs⟩ := Rasmussen.exists_resolved_update_eq w v j
  have hdst : r₁ ++ ((w.get j).1, !(w.get j).2) :: r₂ = Rasmussen.resolved w v := by
    rw [← hv, ← hs, Function.update_eq_self]
  obtain ⟨a', h₁, h₂, h₃, h₄⟩ := exists_split_edge n w v j rfl hr rfl (hs _).symm hdst rfl
    ((flipLetter_resolved w _ j).trans (congrArg (Rasmussen.resolved w) h)) a
  exact ⟨a', h₁, h₂, h₃, h₄.trans (wordCast_wordCast _ _ _).symm⟩

/-- A boundary is a class of its degree. -/
theorem mem_classPiece_of_mem_vertexBoundaries {ε : Fin w.length → Bool} {d : ℤ}
    {x : MvPolynomial (Rasmussen.Mark w) ℚ ⧸ Rasmussen.innerIdeal n w ε}
    (hx : x ∈ Rasmussen.vertexBoundaries n w ε d) : x ∈ Rasmussen.classPiece n w ε d := by
  obtain ⟨z, hz, -, rfl⟩ := (Rasmussen.mem_vertexBoundaries_iff n w).1 hx
  refine Submodule.sum_mem _ fun s _ => ?_
  obtain ⟨q, hq, e⟩ := (Rasmussen.mem_classPiece_iff n w).1 (hz s)
  refine (Rasmussen.mem_classPiece_iff n w).2
    ⟨(Rasmussen.rowPair n w X ε (Rasmussen.outerMark w s)).1 * q, ?_, by rw [e, map_mul]; rfl⟩
  refine ((Rasmussen.hasDegree_rowPair_fst n w ε _).mul hq).congr ?_
  rw [Rasmussen.wideShift_of_forall_ne w ε _ (by
    rw [Rasmussen.outerMark_apply]
    exact Rasmussen.secondMark_ne_zero w s)]
  ring

/-! ### The comparison -/

open Rasmussen

variable (j : ℤ) (v : Fin w.length → Bool)

/-- The tower of a resolution as the quotient by its ideal. -/
noncomputable def classEquiv :
    (resolvedTower (resolved w v)).carrier ≃ₗ[ℚ] MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w v :=
  LinearEquiv.ofBijective (towerClass n w v (resolved w v)) (bijective_towerClass n w rfl)

/-- The degree at a resolution, less its number of thick edges, in terms of writhe and place in
the cube. -/
theorem vertexDegree_sub_length :
    vertexDegree n w j v - (wideLetters (resolved w v)).length =
      j - ((n : ℤ) - 1) * writhe w + cubeDegree w v + ((n : ℤ) - 1) * m := by
  rw [vertexDegree_sub_length_wideLetters]
  ring

/-- A cycle of the quotient comes from a tower cycle of the corresponding degree. -/
theorem classEquiv_symm_cycle (x : vertexCycles n w v (vertexDegree n w j v)) :
    (classEquiv n w v).symm x ∈ towerCycles (wideLetters (resolved w v)) ∧
      (classEquiv n w v).symm x ∈ (resolvedTower (resolved w v)).piece
        (j - ((n : ℤ) - 1) * writhe w + cubeDegree w v + ((n : ℤ) - 1) * m) 0 := by
  obtain ⟨a, ha, hθ, hax⟩ := (mem_vertexCycles_iff_exists n w rfl).1 x.2
  rw [(classEquiv n w v).symm_apply_eq.2 hax.symm, ← vertexDegree_sub_length]
  exact ⟨mem_towerCycles.2 hθ, ha⟩

/-- The cycle of the tower of a cycle of the quotient. -/
noncomputable def cycleLift :
    vertexCycles n w v (vertexDegree n w j v) →ₗ[ℚ] towerCycles (wideLetters (resolved w v)) :=
  ((classEquiv n w v).symm.toLinearMap.comp (Submodule.subtype _)).codRestrict _
    fun x => (classEquiv_symm_cycle n w j v x).1

/-- The lifted cycle is the element of the tower of the given cycle. -/
theorem cycleLift_val (x : vertexCycles n w v (vertexDegree n w j v)) :
    (cycleLift n w j v x).1 = (classEquiv n w v).symm x :=
  rfl

/-- The class in the trace quotient of a cycle of a resolution. -/
noncomputable def cycleTrace :
    vertexCycles n w v (vertexDegree n w j v) →ₗ[ℚ]
      vertexPart n w (j - ((n : ℤ) - 1) * writhe w) v :=
  ((towerTrace n (wideLetters (resolved w v))).comp (cycleLift n w j v)).codRestrict _ fun x => by
    rw [vertexPart, ← map_towerTrace]
    exact ⟨cycleLift n w j v x, (classEquiv_symm_cycle n w j v x).2, rfl⟩

/-- The class in the trace quotient is the tower trace of the lifted cycle. -/
theorem cycleTrace_val (x : vertexCycles n w v (vertexDegree n w j v)) :
    (cycleTrace n w j v x : traceQuotient n _) =
      towerTrace n (wideLetters (resolved w v)) (cycleLift n w j v x) :=
  rfl

/-- Every element of the part of the trace quotient is the class of a cycle. -/
theorem cycleTrace_surjective : Function.Surjective (cycleTrace n w j v) := fun y => by
  obtain ⟨a, ha, hay⟩ := (map_towerTrace n _ _).symm.le y.2
  refine ⟨⟨classEquiv n w v a, (mem_vertexCycles_iff_exists n w rfl).2
    ⟨a, by rw [vertexDegree_sub_length]; exact ha, mem_towerCycles.1 a.2, rfl⟩⟩, Subtype.ext ?_⟩
  rw [cycleTrace_val, ← hay]
  exact congrArg _ (Subtype.ext ((classEquiv n w v).symm_apply_apply _))

/-- A cycle has zero class exactly when it is a boundary. -/
theorem cycleTrace_eq_zero_iff (hn : 0 < n) (x : vertexCycles n w v (vertexDegree n w j v)) :
    cycleTrace n w j v x = 0 ↔
      (x : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w v) ∈
        vertexBoundaries n w v (vertexDegree n w j v) := by
  have hu := (classEquiv_symm_cycle n w j v x).2
  rw [← vertexDegree_sub_length] at hu
  rw [← Subtype.coe_inj, cycleTrace_val, ZeroMemClass.coe_zero, towerTrace_eq_zero_iff hn,
    cycleLift_val]
  conv_rhs => rw [← (classEquiv n w v).apply_symm_apply
    (x : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w v)]
  exact ((towerClass_mem_vertexBoundaries_iff n w hn rfl hu).trans
    ⟨fun h => Soergel.isDetected_bsOn_regular n m _ _ h.1 h.2, fun h =>
      ⟨mem_towerCycles.1 (classEquiv_symm_cycle n w j v x).1,
        isUndetected_of_mem_rowImage hn h⟩⟩).symm

/-- The map of an edge in the quotients gives the map of an edge in the trace quotients. -/
theorem exists_cycle_edge {l : Fin w.length}
    (h : Function.update v l (w.get l).2 l = (w.get l).2 ∧
      Function.update (Function.update v l (w.get l).2) l
        (!(Function.update v l (w.get l).2 l)) = v)
    (hv : v l = !(w.get l).2)
    (x : vertexCycles n w (Function.update v l (w.get l).2)
      (vertexDegree n w j (Function.update v l (w.get l).2))) :
    ∃ t : vertexCycles n w v (vertexDegree n w j v),
      (t : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w v) = edgeMap n w v l x ∧
      (cycleTrace n w j v t : traceQuotient n _) =
        traceMap n ((wordCast (congrArg (vertexWord w) h.2)).toLinearMap.comp
          (vertexFlip w _ l))
          (cycleTrace n w j (Function.update v l (w.get l).2) x : traceQuotient n _) := by
  have hx := classEquiv_symm_cycle n w j (Function.update v l (w.get l).2) x
  obtain ⟨a', hp, hθ, hclass, htr⟩ := exists_tower_edge n w v l hv h.2
    ((classEquiv n w _).symm (x : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w _))
  have hp' := hp _ hx.2
  have hθ' := hθ (mem_towerCycles.1 hx.1)
  have hd : cubeDegree w v = cubeDegree w (Function.update v l (w.get l).2) + 1 := by
    conv_lhs => rw [← h.2]
    exact cubeDegree_update w h.1
  have ht : towerClass n w v _ a' ∈ vertexCycles n w v (vertexDegree n w j v) :=
    (mem_vertexCycles_iff_exists n w rfl).2 ⟨a', by
      rw [vertexDegree_sub_length, hd, ← add_assoc, add_right_comm _ (1 : ℤ)]
      exact hp', hθ', rfl⟩
  refine ⟨⟨_, ht⟩, hclass.trans (congrArg _ ((classEquiv n w _).apply_symm_apply _)), ?_⟩
  rw [cycleTrace_val, cycleTrace_val, towerTrace_apply, towerTrace_apply, traceMap_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  have hsymm : (classEquiv n w v).symm (towerClass n w v _ a') = a' :=
    (classEquiv n w v).symm_apply_apply a'
  exact (congrArg _ hsymm).trans htr

/-- The differential between two resolutions, one letter at a time. -/
theorem exists_cycle_term (u : Fin w.length → Bool) (x : vertexCycles n w u (vertexDegree n w j u))
    (l : Fin w.length) :
    ∃ t : vertexCycles n w v (vertexDegree n w j v),
      (t : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w v) =
        (if v l = !(w.get l).2 then
          ((-1 : ℤ) ^ (Finset.univ.filter fun p : Fin w.length => p < l ∧ v p = true).card) •
            edgeMap n w v l
              (Pi.single (M := fun ε => MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) u x
                (Function.update v l (w.get l).2))
        else 0) ∧
      (cycleTrace n w j v t : traceQuotient n _) =
        (if h : u l = (w.get l).2 ∧ Function.update u l (!u l) = v then
          ((-1 : ℤ) ^ (Finset.univ.filter fun p : Fin w.length => p < l ∧ v p = true).card) •
            (traceMap n ((wordCast (congrArg (vertexWord w) h.2)).toLinearMap.comp
              (vertexFlip w u l))).restrictScalars ℚ
        else 0) (cycleTrace n w j u x) := by
  classical
  by_cases h : u l = (w.get l).2 ∧ Function.update u l (!u l) = v
  · have hv : v l = !(w.get l).2 := by rw [← h.2, Function.update_self, h.1]
    have hu : Function.update v l (w.get l).2 = u := by
      rw [← h.2, Function.update_idem, ← h.1, Function.update_eq_self]
    subst hu
    obtain ⟨t, ht, ht'⟩ := exists_cycle_edge n w j v h hv x
    refine ⟨((-1 : ℤ) ^ (Finset.univ.filter fun p : Fin w.length => p < l ∧ v p = true).card) • t,
      ?_, ?_⟩
    · rw [if_pos hv, Pi.single_eq_same, SetLike.val_smul_of_tower, ht]
    · rw [dif_pos h, LinearMap.smul_apply, map_zsmul, SetLike.val_smul_of_tower, ht']
      rfl
  · refine ⟨0, ?_, ?_⟩
    · split_ifs with hv
      · rw [Pi.single_eq_of_ne fun hu => h (by
          subst hu
          rw [Function.update_self, Function.update_idem, ← hv, Function.update_eq_self]
          exact ⟨rfl, rfl⟩), map_zero, smul_zero]
        rfl
      · rfl
    · rw [dif_neg h, map_zero, LinearMap.zero_apply]
      rfl

/-- **The `sl(n)` homology of a closed braid is the homology of its cube of trace quotients.** -/
theorem nonempty_linkHomology_linearEquiv_traceCube (hn : 0 < n) (i j : ℤ) :
    Nonempty (linkHomology n (Braid.closureDiagram w) (Braid.closureOrientation w) i j ≃ₗ[ℚ]
      CubeHomology (cubeDegree w) (cubeEdge n w (j - ((n : ℤ) - 1) * writhe w)) i) := by
  classical
  obtain ⟨e₁⟩ := nonempty_linkHomology_linearEquiv_cubeRow n w i j
  have hBC : ∀ v, vertexBoundaries n w v (vertexDegree n w j v) ≤
      vertexCycles n w v (vertexDegree n w j v) := fun v x hx => by
    obtain ⟨a, ha, rfl⟩ := (mem_classPiece_iff_exists n w rfl).1
      (mem_classPiece_of_mem_vertexBoundaries n w hx)
    exact (mem_vertexCycles_iff_exists n w rfl).2
      ⟨a, ha, ((towerClass_mem_vertexBoundaries_iff n w hn rfl ha).1 hx).1, rfl⟩
  let e : ∀ u v, (MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w u) →ₗ[ℚ]
      MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w v := fun u v =>
    (LinearMap.proj v).comp ((cubeRowDiff n w).comp
      (LinearMap.single ℚ (fun ε => MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) u))
  have he : ∀ u v x, e u v x = ∑ l : Fin w.length,
      if v l = !(w.get l).2 then
        ((-1 : ℤ) ^ (Finset.univ.filter fun p : Fin w.length => p < l ∧ v p = true).card) •
          edgeMap n w v l (Pi.single (M := fun ε => MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε)
            u x (Function.update v l (w.get l).2))
      else 0 := fun u v x =>
    cubeRowDiff_apply n w (Pi.single (M := fun ε => MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε)
      u x) v
  have heC : ∀ u v, ∀ x ∈ vertexCycles n w u (vertexDegree n w j u),
      e u v x ∈ vertexCycles n w v (vertexDegree n w j v) := fun u v x hx => by
    rw [he]
    refine Submodule.sum_mem _ fun l _ => ?_
    obtain ⟨t, ht, -⟩ := exists_cycle_term n w j v u ⟨x, hx⟩ l
    exact ht ▸ t.2
  obtain ⟨e₂⟩ := nonempty_cubeHomology_subquotient (cubeDegree w)
    (fun v => vertexCycles n w v (vertexDegree n w j v))
    (fun v => vertexBoundaries n w v (vertexDegree n w j v)) hBC (cubeRowDiff n w) e
    (fun x v => by
      conv_lhs => rw [← Finset.univ_sum_single x]
      simp [e, map_sum, Finset.sum_apply])
    (fun u v huv => LinearMap.ext fun x => by
      rw [he, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs with hv
      · rw [Pi.single_eq_of_ne fun hu => huv ?_, map_zero, smul_zero]
        subst hu
        have h := cubeDegree_update w (j := l) (Function.update_self l (w.get l).2 v)
        rwa [Function.update_self, Function.update_idem, ← hv, Function.update_eq_self] at h
      · rfl)
    heC (cubeRow n w) (fun T a x => mem_cubeRow_iff n w) i (fun v => cycleTrace n w j v)
    (fun v => cycleTrace_surjective n w j v) (fun v => cycleTrace_eq_zero_iff n w j v hn)
    (cubeEdge n w (j - ((n : ℤ) - 1) * writhe w)) fun u v x => by
      refine Subtype.ext ?_
      change edgeTrace n w u v (cycleTrace n w j u x) = _
      choose t ht ht' using exists_cycle_term n w j v u x
      rw [show (⟨e u v x, heC u v x x.2⟩ : vertexCycles n w v (vertexDegree n w j v)) = ∑ l, t l
        from Subtype.ext (by
          rw [AddSubmonoidClass.coe_finsetSum]
          exact (he u v x).trans (Finset.sum_congr rfl fun l _ => (ht l).symm)), map_sum,
        AddSubmonoidClass.coe_finsetSum, edgeTrace, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun l _ => (ht' l).symm
  exact ⟨e₁.trans e₂.symm⟩

end Vinyl

end GlFoam
