/-
The differentials of pure chords with commuting classes.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.EnhancedCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.PureCounts

/-!
# Commuting classes

In enhanced data the classes of the torus do not commute with the chords.  If they do, the
differential of a pure chord is that of the Legendrian algebra of the conormal torus, without the
variable of the fibre.

## Main definition

* `KnotContact.commutingMap`: maps of the free algebra to commutative rings.

## Main result

* `KnotContact.LinkChoices.exists_forall_map_dA_eq`
-/

open ComplementaryLemmas (lineWord)
open ContactCurves.ConormalDGA

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- Framed paths of the torus with given coordinates of the ends. -/
theorem IsTorusFrame.exists_framedPath_coord {N : ℝ → Space} {R} (hR : IsTorusFrame K N R)
    {coord : LinkChord K p → Bool → ℝ × ℝ} (h : IsEndCoordinates K N p coord) (c : ReebChord K) :
    ∃ γ : FramedPath K N c, γ.startCoord = coord (c.toLinkChord p) false ∧
      γ.finishCoord = coord (c.toLinkChord p) true := by
  have ha := h.torusPoint_eq (c.toLinkChord p) false c.start_mem
  have hb := h.torusPoint_eq (c.toLinkChord p) true c.finish_mem
  obtain ⟨t, ht⟩ : ∃ t, R (coord (c.toLinkChord p) false) =
      R (coord (c.toLinkChord p) true) * halfTurn t := exists_eq_mul_halfTurn (by
    rw [hR.adPair_eq, hR.adPair_eq, ha, hb]
    rfl)
  obtain ⟨γ, h1, h2, -⟩ := hR.exists_framedPath ha hb ht
  exact ⟨γ, h1, h2⟩

/-- The sum of the classes in a word. -/
theorem fst_alternatingWord {A : Type} {k : ℕ} (β : Fin (k + 1) → Multiplicative (ℤ × ℤ))
    (b : Fin k → A) : Monoid.Coprod.fst (alternatingWord β b) = ∏ j, β j := by
  simp [alternatingWord, map_list_prod, List.map_ofFn, Function.comp_def, List.prod_ofFn,
    Fin.prod_univ_succ]

/-- The map of the free algebra to a commutative ring with the values `t` of the classes and `v` of
the letters. -/
def commutingMap {A S : Type} [CommRing S] (t : Multiplicative (ℤ × ℤ) →* S) (v : A → S) :
    ChordAlgebra A →+* S :=
  (FreeAlgebra.lift S v).toRingHom.comp (wordFree (Int.castRingHom S) t)

theorem commutingMap_inl {A S : Type} [CommRing S] (t : Multiplicative (ℤ × ℤ) →* S) (v : A → S)
    (γ : Multiplicative (ℤ × ℤ)) : commutingMap t v (wordElement (Monoid.Coprod.inl γ)) = t γ :=
  (congrArg (FreeAlgebra.lift S v) (wordFree_inl _ t γ)).trans ((FreeAlgebra.lift S v).commutes _)

theorem commutingMap_alternatingWord {A S : Type} [CommRing S] (t : Multiplicative (ℤ × ℤ) →* S)
    (v : A → S) (r : ℤ) {k : ℕ} (β : Fin (k + 1) → Multiplicative (ℤ × ℤ)) (b : Fin k → A) :
    commutingMap t v (r • wordElement (alternatingWord β b)) =
      r * (∏ j, t (β j)) * (List.ofFn fun i => v (b i)).prod := by
  refine (congrArg (FreeAlgebra.lift S v) (wordFree_alternatingWord _ t r β b)).trans ?_
  rw [map_smul, map_list_prod, List.map_ofFn, smul_eq_mul]
  simp [Function.comp_def]

namespace LinkChoices

variable {D : LinkChoices K}

variable (hD : D.HasFiniteCounts)

/-- **The differential of pure chords with commuting classes** is that of the conormal torus. -/
theorem exists_forall_map_dA_eq : ∃ d, IsFramedDifferential K D.acs d ∧
    ∀ {S : Type} [CommRing S] [Algebra Coefficient S]
      (_ : algebraMap Coefficient S (weightUnit 2) = 1)
      (g : FreeAlgebra Coefficient (ReebChord K) →ₐ[Coefficient] S) (c : PureChord K D.point 1),
      commutingMap ((algebraMap Coefficient S).toMonoidHom.comp torusScalar)
        (fun a : PureChord K D.point 0 => g (FreeAlgebra.ι _ (a.1.toReebChord a.2.1))) (dA hD c) =
      g (d (c.1.toReebChord c.2.1)) := by
  classical
  have hp := D.isRegular.notMem
  obtain ⟨R, hR⟩ := D.isSeifertNormal.exists_isTorusFrame
  let S : LinkCoordinates K D.point := ⟨D.normal, D.isSeifertNormal, R, hR, hp⟩
  choose cap hcap using fun c : ReebChord K =>
    (D.isCapping (c.toLinkChord D.point)).exists_toEndOperator_eq hp
  choose path hpath₀ hpath₁ using hR.exists_framedPath_coord D.isEndCoordinates
  obtain ⟨F₀, hF₀⟩ := S.exists_isChordFraming D.isEndCoordinates
  let F (c : LinkChord K D.point) : S.FramedChord :=
    if h : c.IsPure then (path (c.toReebChord h)).framedChord S else F₀ c
  have hFr (r : ReebChord K) : F (r.toLinkChord D.point) = (path r).framedChord S :=
    dif_pos r.isPure_toLinkChord
  have hF : S.IsChordFraming D.coord F := fun c => by
    by_cases h : c.IsPure
    · obtain ⟨r, rfl⟩ : ∃ r : ReebChord K, r.toLinkChord D.point = c := ⟨c.toReebChord h, rfl⟩
      rw [hFr]
      exact ⟨(path r).isExact_framedChord S, isOver_framedChord (S := S) (path r),
        fun _ => hpath₀ r, fun _ => hpath₁ r⟩
    · rw [show F c = _ from dif_neg h]
      exact hF₀ c
  have hJ := D.isRegular.isRegularStructure
  obtain ⟨C⟩ := (isGeneric_torusData (S := S) (path := path) (cap := cap) hJ
    D.isRegular.nondegenerate.hasMorseLinkChords).nonempty_count
  have hsum := isSumOverClasses_conormalValue (torusCount C) fun _ _ hD hDE _ hσ =>
    hσ.of_isSame hJ hD hDE
  -- the weights and the words of discs of the torus
  have hweight (G : ConeDisc K D.acs) : ∃ (A : Fin (G.arity + 1) → Fin 3 → ℤ),
      G.HasFramedWeight D.isSeifertNormal path (fun l => ∑ j, A j l) ∧
        (G.toLinkDisc D.point).HasKnotWord D.normal D.coord 0
          (fun j => Multiplicative.ofAdd (A j 0, A j 1))
            fun i => ⟨(G.negative i).toLinkChord D.point, ReebChord.isPure_toLinkChord _⟩ := by
    obtain ⟨A, hA⟩ := (G.isFramedDisc S path).exists_hasClasses G.puncture_strictMono
    refine ⟨A, (G.hasFramedWeight_of_hasClasses S path hA).2, ?_⟩
    have h1 := (G.toLinkDisc D.point).hasKnotWord (S := S) D.isEndCoordinates hF (A := A) (by
      have he : (G.toLinkDisc D.point).framedEnd F =
          fun i => (path (G.negative i)).framedChord S := funext fun i => hFr _
      rw [he]
      exact (hFr G.positive).symm ▸ hA) (lo := 0) (m := G.arity)
      (by simp [ConeDisc.toLinkDisc])
      (b := fun i => ⟨(G.negative i).toLinkChord D.point, ReebChord.isPure_toLinkChord _⟩)
      (fun i => by simp [ConeDisc.toLinkDisc]) G.positive.isPure_toLinkChord.2
    simp only [zero_add] at h1
    exact h1
  have hclasses {G : ConeDisc K D.acs} {w : ChordWord (PureChord K D.point 0)}
      (hw : HasPureWord D.normal D.coord (G.toLinkDisc D.point) w) :
      ∃ m, G.HasFramedWeight D.isSeifertNormal path m ∧
        (Monoid.Coprod.fst w).toAdd = (m 0, m 1) := by
    obtain ⟨β, b, hβ, rfl⟩ := hw
    obtain ⟨A, hA, hA'⟩ := hweight G
    obtain ⟨rfl, -⟩ := hβ.eq hA'
    refine ⟨_, hA, ?_⟩
    exact (congrArg Multiplicative.toAdd (fst_alternatingWord _ _)).trans
      ((toAdd_prod ..).trans (Prod.ext Prod.fst_sum Prod.snd_sum))
  refine ⟨conormalValue (torusCount C), ⟨hJ, D.normal, D.isSeifertNormal, cap, path, hsum⟩,
    fun {S'} _ _ hU g c => ?_⟩
  obtain ⟨k', F', s', m', h1', h2', h3', h4'⟩ := hsum (c.1.toReebChord c.2.1)
  obtain ⟨k, E, s, v, h1, h2, h3, h4⟩ := (hD.count_dA c).exists.choose_spec
  choose β b hb hv using fun i => (h1 i).2.2
  have hchord (i l) : (E i).chord l = b i l := by simpa using ((hb i).2.1 l).2
  choose G hG using fun i => LinkDisc.exists_toLinkDisc_eq hp (h1 i).1.1 ((h1 i).1.2.1 ▸ c.2.1)
    fun l => hchord i l ▸ (b i l).2.1
  -- the common values of the two sums
  let weight (x : ℤˣ × ℤ × ℤ) : Coefficient :=
    AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm ![x.2.1, x.2.2, 0]) (x.1 : ℤ)
  let value (x : ℤˣ × ℤ × ℤ) (E : ConeDisc K D.acs) : S' :=
    algebraMap Coefficient S' (weight x) * g (lineWord E)
  have hU' (m : Fin 3 → ℤ) (σ : ℤˣ) : algebraMap Coefficient S'
      (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm m) (σ : ℤ)) =
        algebraMap Coefficient S' (weight (σ, m 0, m 1)) := by
    have h5 : Units.map (algebraMap Coefficient S').toMonoidHom (weightUnit 2) = 1 := Units.ext hU
    have h6 : algebraMap Coefficient S' (weightUnit 2 ^ m 2 : Coefficientˣ) = 1 := by
      have h7 := congrArg Units.val (map_zpow (Units.map (algebraMap Coefficient S').toMonoidHom)
        (weightUnit 2) (m 2))
      rwa [h5, one_zpow] at h7
    rw [← mul_one (algebraMap Coefficient S' (weight _)), ← h6, ← map_mul, coe_weightUnit_zpow,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 2
    ext i
    fin_cases i <;> simp
  have hd : g (conormalValue (torusCount C) (c.1.toReebChord c.2.1)) =
      ∑ i, value (s' i, m' i 0, m' i 1) (F' i) := by
    rw [h4', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Algebra.smul_def, hU']
  have hword (E : ConeDisc K D.acs) :
      lineWord E = ((List.ofFn E.negative).map (FreeAlgebra.ι Coefficient)).prod := by
    rw [lineWord, List.map_ofFn]
    rfl
  have hsame {E E' : ConeDisc K D.acs} (h : E.IsSame E') : lineWord E = lineWord E' := by
    obtain ⟨_, _, _, _, _, hn, _, hi, _⟩ := h
    rw [hword, hword, List.ofFn_congr hn.symm]
    exact congrArg (fun l => (List.map _ (List.ofFn l)).prod) (funext fun i => (hi i).1.symm)
  have hletters (i) : (List.ofFn (b i)).map (fun a => a.1.toReebChord a.2.1) =
      List.ofFn (G i).negative := by
    refine List.map_injective_iff.2 (ReebChord.toLinkChord_injective (p := D.point)) ?_
    rw [List.map_ofFn, List.map_ofFn, List.map_ofFn]
    exact ((congrArg (fun E => List.ofFn E.chord) (hG i)).trans
      (congrArg List.ofFn (funext (hchord i)))).symm
  have hA : commutingMap ((algebraMap Coefficient S').toMonoidHom.comp torusScalar)
      (fun a : PureChord K D.point 0 => g (FreeAlgebra.ι _ (a.1.toReebChord a.2.1))) (dA hD c) =
        ∑ i, value (s i, (Monoid.Coprod.fst (v i)).toAdd) (G i) := by
    rw [dA, h4, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 := fibreScalar_mul_prod_torusScalar (fun j => ![(β i j).toAdd.1, (β i j).toAdd.2])
      (m := ![(Monoid.Coprod.fst (v i)).toAdd.1, (Monoid.Coprod.fst (v i)).toAdd.2, 0])
      (fun l => by
        rw [hv i, fst_alternatingWord, toAdd_prod]
        fin_cases l
        exacts [Prod.fst_sum, Prod.snd_sum]) (s i)
    have h6 : fibreScalar ((s i : ℤ) • LaurentPolynomial.T 0) = (s i : ℤ) := by
      rw [LaurentPolynomial.T_zero, map_zsmul, map_one, zsmul_one]
    have h7 : g (lineWord (G i)) = (List.ofFn fun j =>
        g (FreeAlgebra.ι _ ((b i j).1.toReebChord (b i j).2.1))).prod := by
      rw [hword, ← hletters, map_list_prod, List.map_map, List.map_map, List.map_ofFn]
      rfl
    have h8 : algebraMap Coefficient S' (weight (s i, (Monoid.Coprod.fst (v i)).toAdd)) =
        (s i : ℤ) * ∏ j, algebraMap Coefficient S' (torusScalar (β i j)) := by
      rw [show weight _ = _ from h5.symm, map_mul, map_prod]
      refine congrArg₂ _ ?_ rfl
      exact (congrArg _ h6).trans (map_intCast ..)
    rw [show value _ _ = _ from congrArg₂ (· * ·) h8 h7, hv i, commutingMap_alternatingWord]
    rfl
  rw [hd, hA]
  refine sum_classes_eq (V := ℤˣ × ℤ × ℤ)
    (counted := fun E : ConeDisc K D.acs => E.positive = c.1.toReebChord c.2.1 ∧ E.IsRigid)
    (same := ConeDisc.IsSame) (value := fun E x => E.HasFramedSign cap x.1 ∧
      ∃ m, E.HasFramedWeight D.isSeifertNormal path m ∧ x.2 = (m 0, m 1)) isSame_trans
    (fun {E x y} h h' => ?_) value (fun x h => congrArg (_ * g ·) (hsame h))
    (fun i => ⟨⟨?_, ?_⟩, ?_, ?_⟩) (fun j => (h1' j).1) (fun i j hij => h2 i j ?_) h2'
    (fun E hE => ?_) fun E hE => (h3' E hE).imp fun _ h => ⟨h.1, h.2.1, _, h.2.2, rfl⟩
  · obtain ⟨h5, m, h6, h7⟩ := h
    obtain ⟨h8, m', h9, h10⟩ := h'
    exact Prod.ext (h5.eq h8) (by rw [h7, h10, hasFramedWeight_eq E h6 h9])
  · exact ReebChord.toLinkChord_injective ((congrArg LinkDisc.top (hG i)).trans (h1 i).1.2.1)
  · exact (G i).dimension_toLinkDisc.1 (hG i ▸ (h1 i).1.2.2)
  · exact hasSign_of_toLinkDisc hcap (hG i ▸ (h1 i).2.1)
  · exact hclasses (hG i ▸ (h1 i).2.2)
  · rw [← hG i, ← hG j]
    exact ConeDisc.isSame_toLinkDisc.2 hij
  · obtain ⟨i, h5, h6, h7⟩ := h3 (E.toLinkDisc D.point) ⟨fun _ => rfl,
      congrArg (ReebChord.toLinkChord D.point) hE.1, E.dimension_toLinkDisc.2 hE.2⟩
    exact ⟨i, ConeDisc.isSame_toLinkDisc.1 (hG i ▸ h5), hasSign_of_toLinkDisc hcap h6,
      hclasses h7⟩

end LinkChoices

end KnotContact

end
