/-
Examples of open surfaces for the exact sequence of glued surfaces.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.AnnulusBases
import Canon.Lemmas.RelativeCohomology.UnitClass
import Canon.Lemmas.StatementNotions.OpenModuli.CompositeExists
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Existence
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Orientations
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.RelativeLines
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.SimplyConnected
import Canon.StatementNotions.OpenModuli.SurfaceChains

/-!
# Open surfaces in the exact sequence of glued surfaces

## Main results

* `StatementNotions.OpenModuli.exists_isAdapted_of_isEmpty`: a pair that is glued to nothing.
* `StatementNotions.OpenModuli.finrank_disc_outgoing`: the cohomology of a disc relative to its
  outgoing boundaries.
* `StatementNotions.OpenModuli.exists_composite_discs`: an annulus that is glued from two discs.
-/

noncomputable section

namespace StatementNotions.OpenModuli

open AlgebraicTopology ChainFactorization DetCohomology Function Module Set

section Empty

variable {K : Type*} [CommRing K] {d : ℤ} {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  [IsEmpty T] {A E : Set S}

/-- A basis with another name for the number of its members. -/
theorem apply_reindex_finCongr {V W : Type} [AddCommGroup V] [Module ℤ V] [AddCommGroup W]
    [Module ℤ W] (s : linePower K d V W) {m k l : ℕ} (b : Basis (Fin m) ℤ V) (h : k = l)
    (c : Basis (Fin k) ℤ W) : s.1 m k b c = s.1 m l b (c.reindex (finCongr h)) := by
  subst h
  exact congrArg (s.1 m k b) (Basis.eq_of_apply_eq fun i => by simp)

/-- Gluing nothing does not change a class. -/
theorem isExtension_of_isEmpty (g : C(T, S)) (i : ℕ) (x : relativeCohomology ℤ S ℤ E i) :
    IsExtension (A := E) (C := E) (.id S) g x x := by
  have key : ∀ D, D = E → ∀ h : MapsTo (ContinuousMap.id S) E D, ∃ w : relativeCohomology ℤ S ℤ D i,
      relativeCohomology.map ℤ ℤ i (.id S) h w = x := by
    rintro _ rfl h
    exact ⟨x, LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ _ i _) x⟩
  obtain ⟨w, hw⟩ := key (E ∪ range g) (by rw [range_eq_empty, union_empty]) subset_union_left
  exact ⟨_, w, hw, hw⟩

/-- The lines of a pair and of the same pair glued to nothing. -/
theorem exists_isAdapted_of_isEmpty (hE : E = A) (a : Res (relCoboundary A)) (g : C(T, S))
    (r : pairLine K d A) : ∃ (t : pairLine K d E) (u : pairLine K d (∅ : Set T))
      (y₀ : Basis (Fin 0) ℤ (relativeCohomology ℤ T ℤ ∅ 0))
      (y₁ : Basis (Fin 0) ℤ (relativeCohomology ℤ T ℤ ∅ 1)) (p k : ℕ)
      (x₀ : Basis (Fin p) ℤ (relativeCohomology ℤ S ℤ E 0))
      (x₁ : Basis (Fin (0 + k)) ℤ (relativeCohomology ℤ S ℤ E 1))
      (z₀ : Basis (Fin (p + 0)) ℤ (relativeCohomology ℤ S ℤ A 0))
      (z₁ : Basis (Fin (k + 0)) ℤ (relativeCohomology ℤ S ℤ A 1)),
      HEq t r ∧ u.1 0 0 y₀ y₁ = 1 ∧ r.1 _ _ z₀ z₁ = t.1 _ _ x₀ x₁ ∧
        IsAdapted (A := E) (B := ∅) (C := A) (.id S) g p 0 0 k 0 x₀ x₁ y₀ y₁ z₀ z₁ := by
  subst hE
  obtain ⟨-, y₀, y₁, -⟩ := PairOrientation.exists_isOne (A := (∅ : Set T)) fun q => isEmptyElim q
  obtain ⟨u, hu⟩ := linePower.exists_apply_eq (K := K) (d := d) y₀ y₁ 1
  obtain ⟨p, k, ⟨b⟩, ⟨c⟩⟩ := exists_bases a
  refine ⟨r, u, y₀, y₁, p, k, b, c.reindex (finCongr (zero_add k).symm), b, c, HEq.rfl, hu, ?_,
    fun i => isExtension_of_isEmpty g 0 _, finZeroElim, finZeroElim, fun i => ?_, finZeroElim⟩
  · exact apply_reindex_finCongr r b _ c
  · rw [Basis.reindex_apply, show (finCongr _).symm (i.natAdd 0) = i from Fin.ext (zero_add _)]
    exact isExtension_of_isEmpty g 1 _

end Empty

variable {α β : OpenBoundary Unit} {X : OpenClosedFamily α.1 β.1 0}

/-- The cohomology of a disc relative to its outgoing boundaries. -/
theorem finrank_disc_outgoing [SimplyConnectedSpace X.carrier] {m : ℕ}
    (hβ : β.1.numOpen = m + 1) :
    finrank ℤ (relativeCohomology ℤ (ExtendedSimplex 0 × X.carrier) ℤ X.outgoingPart 0) = 0 ∧
      finrank ℤ (relativeCohomology ℤ (ExtendedSimplex 0 × X.carrier) ℤ X.outgoingPart 1) = m := by
  have : SimplyConnectedSpace (ExtendedSimplex 0 × X.carrier) := SimplyConnectedSpace.prod
  have h0 : Subsingleton (LinearMap.ker (relCoboundary X.outgoingPart)) := by
    refine subsingleton_of_forall_eq 0 fun f => Subtype.ext (Subtype.ext (funext fun q => ?_))
    let k : Fin β.1.numOpen := ⟨0, by rw [hβ]; exact m.succ_pos⟩
    obtain ⟨w⟩ : Nonempty halfAnnulus := inferInstance
    let q' : ExtendedSimplex 0 × X.carrier := (q.1, X.outgoing (.inr k) q.1 w)
    have h1 := congrFun (congrFun (congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 f.2)) q') q)
      (PathConnectedSpace.somePath q' q)
    exact (sub_eq_zero.1 h1).trans (f.1.2 q' ⟨k, _, rfl⟩)
  have : SimplyConnectedSpace X.toOpen.carrier := ‹SimplyConnectedSpace X.carrier›
  have h1 : (finrank ℤ (relativeCohomology ℤ (ExtendedSimplex 0 × X.carrier) ℤ X.outgoingPart 0) -
      finrank ℤ (relativeCohomology ℤ (ExtendedSimplex 0 × X.carrier) ℤ X.outgoingPart 1) : ℤ) =
        1 - β.1.numOpen := X.toOpen.degree_of_simplyConnected
  have h2 : finrank ℤ (relativeCohomology ℤ (ExtendedSimplex 0 × X.carrier) ℤ X.outgoingPart 0) =
      0 := (relH0Equiv X.outgoingPart).finrank_eq.trans finrank_zero_of_subsingleton
  rw [h2, hβ] at h1
  exact ⟨h2, by omega⟩

/-- A surface without outgoing open boundaries. -/
theorem outgoingPart_eq_empty (hβ : β.1.numOpen = 0) : X.outgoingPart = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => (k.cast hβ).elim0

/-- The cohomology of a disc without outgoing boundaries. -/
theorem finrank_disc [SimplyConnectedSpace X.carrier] (hβ : β.1.numOpen = 0) :
    finrank ℤ (relativeCohomology ℤ (ExtendedSimplex 0 × X.carrier) ℤ X.outgoingPart 0) = 1 ∧
      finrank ℤ (relativeCohomology ℤ (ExtendedSimplex 0 × X.carrier) ℤ X.outgoingPart 1) = 0 := by
  rw [outgoingPart_eq_empty hβ]
  exact X.finrank_cohomology_of_simplyConnected

/-- The unit class of a surface without outgoing boundaries is not zero. -/
theorem nontrivial_cohomology_zero [Nonempty X.carrier] (hβ : β.1.numOpen = 0) :
    Nontrivial (relativeCohomology ℤ (ExtendedSimplex 0 × X.carrier) ℤ X.outgoingPart 0) :=
  ⟨_, 0, fun h => one_ne_zero ((relativeCohomology.smul_unitClass_eq_zero_iff ℤ
    (outgoingPart_eq_empty hβ) 1).1 ((one_smul ℤ _).trans h))⟩

/-- A disc with any number of open boundaries. -/
theorem exists_simplyConnected (α β : OpenBoundary Unit) {k : ℕ}
    (f : Fin α.1.numOpen ⊕ Fin β.1.numOpen ≃ Fin k ⊕ Fin 1) :
    ∃ X : OpenClosedFamily α.1 β.1 0, SimplyConnectedSpace X.carrier := by
  obtain ⟨D, hD⟩ := exists_isPolygon (n := 0) α.2 β.2 f (fun _ => ()) (fun _ _ => rfl)
    fun _ _ => rfl
  exact ⟨D.toOpenClosed, hD.simplyConnectedSpace⟩

/-- An annulus that is glued from a disc with two outgoing open boundaries and a disc with two
incoming ones. -/
theorem exists_composite_discs : ∃ (α β γ : OpenBoundary Unit) (X : OpenClosedFamily α.1 β.1 0)
    (Y : OpenClosedFamily β.1 γ.1 0) (Z : OpenClosedFamily α.1 γ.1 0) (i : _) (j : _),
      OpenClosedFamily.IsComposite X Y Z i j ∧ SimplyConnectedSpace X.carrier ∧
        SimplyConnectedSpace Y.carrier ∧ β.1.numOpen = 2 ∧ γ.1.numOpen = 0 := by
  let α : OpenBoundary Unit := ⟨⟨0, 0, fun _ => (), fun _ => ()⟩, rfl⟩
  let β : OpenBoundary Unit := ⟨⟨0, 2, fun _ => (), fun _ => ()⟩, rfl⟩
  obtain ⟨X, hX⟩ := exists_simplyConnected α β (k := 1) ((Equiv.emptySum (Fin 0) (Fin 2)).trans
    (finSumFinEquiv (m := 1) (n := 1)).symm)
  obtain ⟨Y, hY⟩ := exists_simplyConnected β α (k := 1) ((Equiv.sumEmpty (Fin 2) (Fin 0)).trans
    (finSumFinEquiv (m := 1) (n := 1)).symm)
  obtain ⟨Z, i, j, h⟩ := SurfaceFamily.exists_isComposite X.toOpen Y.toOpen
  exact ⟨α, β, α, X, Y, Z.toOpenClosed, i, j, OpenClosedFamily.isComposite_toOpen_iff.1 h, hX, hY,
    rfl, rfl⟩

end StatementNotions.OpenModuli
