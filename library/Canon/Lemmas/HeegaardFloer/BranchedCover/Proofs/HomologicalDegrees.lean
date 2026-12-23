/-
The spectral sequence of Ozsváth and Szabó in the homological degrees of the Khovanov complex.
-/
import Canon.HeegaardFloer.BranchedCover.Proofs
import Canon.Lemmas.Homology.PageRenumbering

/-!
# The spectral sequence of a branched double cover in homological degrees

The homological degree of a chain of the reduced Khovanov complex is its height less the number of
negative crossings.  The filtration of the spectral sequence of Ozsváth and Szabó can be numbered by
this degree.

## Main results

* `HeegaardFloer.exists_spectralSequence_homologicalDegree`.
-/

open scoped Manifold

namespace HeegaardFloer

/-- **The spectral sequence of Ozsváth and Szabó in homological degrees.**  The filtration can be
numbered so that `E₁` in degree `i` is the part of homological degree `i` of the reduced Khovanov
complex: the chains of height `q`, where `i` is `q` less the number of negative crossings. -/
theorem exists_spectralSequence_homologicalDegree {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o L)
    (o' : D.mirror.Orientation) (p : D.mirror.Edge) :
    ∃ C : FilteredComplex.OfModules.{0, 0} (ZMod 2) (ComplexShape.refl Unit),
      C.HasFiniteLength ∧
      (∃ e : ∀ i q : ℤ, i + (Finset.univ.filter fun c => D.mirror.sign o' c = -1).card = q →
          (FilteredComplex.page C.differential C.differential
            (C.piece ()) (C.piece ()) (C.piece ()) 1 i ≃ₗ[ZMod 2]
          KhovanovB.reducedChains (ZMod 2) D.mirror p q),
        ∀ i q h h', (e (i + 1) (q + 1) h').toLinearMap ∘ₗ
            FilteredComplex.pageDifferential C.differential C.differential C.differential
              (C.piece ()) (C.piece ()) (C.piece ()) (C.piece ())
              C.differential_comp_self C.differential_comp_self 1 i =
          KhovanovB.reducedChainDifferential (ZMod 2) D.mirror p q ∘ₗ (e i q h).toLinearMap) ∧
      (∀ i, Nonempty (FilteredComplex.page C.differential C.differential
          (C.piece ()) (C.piece ()) (C.piece ()) 2 i ≃ₗ[ZMod 2]
        DirectSum ℤ fun j => KhovanovB.reducedHomology (ZMod 2) D.mirror o' p i j)) ∧
      FilteredComplex.Converges C.differential C.differential
        (C.piece ()) (C.piece ()) (C.piece ()) ∧
      ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
        (π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover π L.carrier →
          IsHatHomology Y (↥(LinearMap.ker C.differential) ⧸
            (LinearMap.range C.differential).submoduleOf (LinearMap.ker C.differential)) := by
  obtain ⟨C, ⟨a, b, hab⟩, ⟨e, he⟩, h2, -, -, hY⟩ :=
    exists_spectral_sequence_reducedChains_isHatHomology_proved L D o hD o' p
  set n : ℤ := ↑(Finset.univ.filter fun c => D.mirror.sign o' c = -1).card
  let F (i : ℤ) := C.piece () (i + n)
  choose E hE using fun (r i q : ℤ) (h : i + n = q) =>
    FilteredComplex.exists_page_equiv_add C.differential C.differential
      (C.piece ()) (C.piece ()) (C.piece ()) r h
  have hF : Antitone F := fun i j h => C.antitone () (by omega)
  have hd (i : ℤ) : F i ≤ (F i).comap C.differential := C.piece_le_comap () () _ rfl
  have ha {i : ℤ} (hi : i ≤ a - n) : F i = ⊤ :=
    ((hab () _).1 (by omega)).trans (by simpa using C.iSup_component)
  refine ⟨⟨C.space, C.differential, C.component, fun _ => F, fun _ => hF,
      fun _ _ => C.piece_le_component () _, C.iSupIndep_component, C.iSup_component,
      C.differential_comp_self, C.component_le_comap, C.component_le_ker, fun _ _ i _ => hd i⟩,
    ⟨a - n, b - n, fun _ i => ⟨fun h => (hab () _).1 (by omega), fun h => (hab () _).2 (by omega)⟩⟩,
    ⟨fun i q h => (E 1 i q h).trans (e q), fun i q h h' => LinearMap.ext fun x => ?_⟩, fun i => ?_,
    FilteredComplex.converges_of_bounded _ _ _ _ _ C.differential_comp_self
      (fun i => hF (by omega)) (fun i => hF (by omega)) (fun i => hF (by omega)) hd hd
      (fun i hi => (ha hi).trans (ha le_rfl).symm) ((hab () (b - n + n)).2 (by omega)) fun i => ?_,
    hY⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    let z : ↥(FilteredComplex.cycles C.differential (C.piece ()) (C.piece ()) 1 q) :=
      ⟨x, h ▸ hx.1, by simpa [F, ← h, add_right_comm i 1 n] using hx.2⟩
    refine (congrArg (e (q + 1)) (hE 1 (i + 1) (q + 1) h' _ (FilteredComplex.cyclesMap _ _ _ _ _
      C.differential_comp_self 1 q z) rfl)).trans ((LinearMap.congr_fun (he q)
      (Submodule.Quotient.mk z)).trans ?_)
    exact congrArg (KhovanovB.reducedChainDifferential (ZMod 2) D.mirror p q ∘ e q)
      (hE 1 i q h _ z rfl).symm
  · obtain ⟨f⟩ := h2 (i + n)
    rw [add_sub_cancel_right] at f
    exact ⟨(E 2 i _ rfl).trans f⟩
  · exact inf_le_right.trans
      ((LinearMap.range_eq_map C.differential).le.trans (Submodule.map_mono (ha le_rfl).ge))

end HeegaardFloer
