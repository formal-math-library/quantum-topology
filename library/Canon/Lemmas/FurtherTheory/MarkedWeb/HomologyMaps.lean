import Canon.Lemmas.FurtherTheory.FoamCategories.MarkedWebHomotopy
import Canon.Lemmas.FurtherTheory.MarkedWeb.Homology

/-!
# The homology of webs under morphisms

Morphisms of factorizations keep the cycles and the boundaries, so they act on the homology of
webs, and null-homotopic maps act by zero.

## Main results

* `FurtherTheory.MarkedWeb.mem_boundaries_of_isNullHomotopic`: null-homotopic maps act by zero.
* `FurtherTheory.MarkedWeb.nonempty_homology_equiv_of_homotopy`: homotopy equivalences act by
  isomorphisms.
-/

open MvPolynomial FoamCat FoamCat.MarkedWeb

namespace FurtherTheory.MarkedWeb

variable {B : Type} {col : B → ℕ} {W W' : FoamCat.MarkedWeb B col} {k : Type} [CommRing k] {N : ℕ}
  {f : W.Space k →ₗ[k] W'.Space k} {x : W.Space k} {i : ℤ}

/-- Maps linear over the ring of the boundary keep the multiples of the boundary variables. -/
theorem map_mem_boundaryMultiples (hf : IsBoundaryLinear f) (hx : x ∈ W.boundaryMultiples k) :
    f x ∈ W'.boundaryMultiples k := by
  rw [boundaryMultiples, Submodule.restrictScalars_mem] at hx ⊢
  refine Submodule.smul_induction_on hx (fun p hp y _ => ?_) fun y z hy hz => by
    rw [map_add]; exact add_mem hy hz
  induction hp using Submodule.span_induction generalizing y with
  | mem p hp =>
    obtain ⟨q, hq, rfl⟩ := hp
    refine (congrArg (· ∈ _) (hf q y)).mpr ?_
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hq) trivial
  | zero => rw [zero_smul, map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [add_smul, map_add]; exact add_mem (hp y trivial) (hq y trivial)
  | smul a p _ hp => rw [smul_assoc, ← smul_comm]; exact hp (a • y) trivial

/-- Morphisms keep cycles. -/
theorem map_mem_cycles (hf : IsMorphism N f i) (hx : x ∈ W.cycles k N) : f x ∈ W'.cycles k N := by
  have h := map_mem_boundaryMultiples hf.1 hx
  have e := LinearMap.congr_fun hf.2.2 x
  exact (congrArg (· ∈ W'.boundaryMultiples k) e).mp h

/-- Morphisms keep boundaries. -/
theorem map_mem_boundaries (hf : IsMorphism N f i) (hx : x ∈ W.boundaries k N) :
    f x ∈ W'.boundaries k N := by
  obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  refine Submodule.mem_sup.2 ⟨_, ⟨f y, rfl⟩, _, map_mem_boundaryMultiples hf.1 hz, ?_⟩
  rw [map_add]
  exact congrArg (· + _) (LinearMap.congr_fun hf.2.2 y).symm

/-- Null-homotopic maps take cycles to boundaries. -/
theorem mem_boundaries_of_isNullHomotopic (hf : IsNullHomotopic N f i) (hx : x ∈ W.cycles k N) :
    f x ∈ W'.boundaries k N := by
  obtain ⟨h, hh, -, rfl⟩ := hf
  refine Submodule.mem_sup.2 ⟨_, ⟨h x, rfl⟩, _, map_mem_boundaryMultiples hh hx, add_comm _ _⟩

/-- The map that a morphism gives on the classes. -/
theorem exists_classMap (hf : IsMorphism N f i) :
    ∃ F : W.Space k ⧸ W.boundaries k N →ₗ[k] W'.Space k ⧸ W'.boundaries k N,
      (∀ x, F (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x)) ∧
        ∀ ε j, ∀ z ∈ classes W k N (ε, j), F z ∈ classes W' k N (ε, j + i) := by
  refine ⟨(W.boundaries k N).mapQ _ f fun x hx => map_mem_boundaries hf hx, fun x => rfl, ?_⟩
  rintro ε j _ ⟨x, ⟨hx, hc⟩, rfl⟩
  have h := hf.2.1 ε j x hx
  rw [add_zero] at h
  exact ⟨f x, ⟨h, map_mem_cycles hf hc⟩, rfl⟩

/-- A morphism that is bijective on the classes of cycles is an isomorphism in every parity and
degree. -/
theorem nonempty_homology_equiv_of_bijective (hf : IsMorphism N f i)
    (hinj : ∀ x ∈ W.cycles k N, f x ∈ W'.boundaries k N → x ∈ W.boundaries k N)
    (hsurj : ∀ z ∈ W'.cycles k N, ∃ x ∈ W.cycles k N, z - f x ∈ W'.boundaries k N) (ε : ZMod 2)
    (j : ℤ) :
    Nonempty ((W.piece k N).homology ε j ≃ₗ[k] (W'.piece k N).homology ε (j + i)) := by
  obtain ⟨F, hF, hFm⟩ := exists_classMap hf
  refine ⟨LinearEquiv.ofBijective (F.restrict (hFm ε j))
    ⟨(injective_iff_map_eq_zero _).2 ?_, ?_⟩⟩
  · rintro ⟨_, x, hx, rfl⟩ h
    have h' : F (Submodule.Quotient.mk x) = 0 := congrArg Subtype.val h
    rw [hF, Submodule.Quotient.mk_eq_zero] at h'
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (hinj x hx.2 h'))
  · rintro ⟨_, x, ⟨hx, hc⟩, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hsurj x hc
    refine ⟨⟨_, W.pieceProjection k N ε j y, ⟨pieceProjection_mem _ _ _,
      pieceProjection_mem_cycles _ _ hy⟩, rfl⟩, Subtype.ext ?_⟩
    change F (Submodule.Quotient.mk _) = Submodule.Quotient.mk x
    rw [hF, eq_comm, Submodule.Quotient.eq, ← pieceProjection_map hf.2.1, add_zero]
    have h := pieceProjection_mem_boundaries ε (j + i) hxy
    rwa [map_sub, pieceProjection_of_mem hx, if_pos ⟨rfl, rfl⟩] at h

/-- **Homotopy equivalences of factorizations give isomorphisms of homology.** -/
theorem nonempty_homology_equiv_of_homotopy {g : W'.Space k →ₗ[k] W.Space k}
    (hf : IsMorphism N f i) (hg : IsMorphism N g (-i))
    (hgf : IsNullHomotopic N (g ∘ₗ f - LinearMap.id) 0)
    (hfg : IsNullHomotopic N (f ∘ₗ g - LinearMap.id) 0) (ε : ZMod 2) (j : ℤ) :
    Nonempty ((W.piece k N).homology ε j ≃ₗ[k] (W'.piece k N).homology ε (j + i)) := by
  obtain ⟨F, hF, hFm⟩ := exists_classMap hf
  obtain ⟨G, hG, hGm⟩ := exists_classMap hg
  have hGm' : ∀ z ∈ classes W' k N (ε, j + i), G z ∈ classes W k N (ε, j) := fun z hz => by
    have h := hGm ε (j + i) z hz
    rwa [add_neg_cancel_right] at h
  refine ⟨LinearEquiv.ofLinearMap (F.restrict (hFm ε j)) (G.restrict hGm')
    (LinearMap.ext fun z => Subtype.ext ?_) (LinearMap.ext fun z => Subtype.ext ?_)⟩
  · obtain ⟨_, x, ⟨-, hc⟩, rfl⟩ := z
    change F (G (Submodule.Quotient.mk x)) = Submodule.Quotient.mk x
    rw [hG, hF]
    exact (Submodule.Quotient.eq _).2 (mem_boundaries_of_isNullHomotopic hfg hc)
  · obtain ⟨_, x, ⟨-, hc⟩, rfl⟩ := z
    change G (F (Submodule.Quotient.mk x)) = Submodule.Quotient.mk x
    rw [hF, hG]
    exact (Submodule.Quotient.eq _).2 (mem_boundaries_of_isNullHomotopic hgf hc)

end FurtherTheory.MarkedWeb
