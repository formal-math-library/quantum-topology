import Canon.Lemmas.GeometricCanonicalBasis.ConstantSheaf
import Canon.Lemmas.GeometricCanonicalBasis.LocalExtension
import Canon.Lemmas.GeometricCanonicalBasis.LocalLift
import Canon.Lemmas.GeometricCanonicalBasis.PushforwardComp
import Canon.Lemmas.GeometricCanonicalBasis.Restriction

/-!
# Lisse sheaves

A sheaf of `ℚ̄_ℓ`-modules is lisse if and only if it has local bases everywhere locally for the
pro-étale topology, or equivalently if its inverse images along the members of a weakly étale
covering are free of finite rank.

## Main results

* `isLisse_iff_forall_mem`, `isLisse_iff_pullback`: the two descriptions of lisse sheaves.
* `AdicSheaf.IsLisse.pullback`: inverse images of lisse sheaves are lisse.
* `AdicSheaf.IsLisse.of_shortExact`: extensions of lisse sheaves are lisse.
* `AdicSheaf.IsLisse.kernel_of_epi`: the kernel of an epimorphism of lisse sheaves is lisse.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {F : AdicSheaf ℓ X}

/-- The sieve of the morphisms to an object of the pro-étale site over whose source a sheaf has a
local basis. -/
def freeSieve (F : AdicSheaf ℓ X) (U : X.ProEt) : Sieve U where
  arrows V _ := ∃ (n : ℕ) (e : Fin n → F.val.obj (op V)), IsLocalBasis e
  downward_closed := fun ⟨n, _, he⟩ g ↦ ⟨n, _, he.restrict g⟩

/-- A sheaf is lisse if and only if it has local bases everywhere locally. -/
theorem isLisse_iff_forall_mem :
    F.IsLisse ↔ ∀ U, freeSieve F U ∈ Scheme.ProEt.topology X U := by
  refine ⟨fun ⟨J, V, hV, h⟩ U ↦ GrothendieckTopology.superset_covering _ ?_ (hV U), fun h ↦
    ⟨{V : X.ProEt // ∃ (n : ℕ) (e : Fin n → F.val.obj (op V)), IsLocalBasis e}, Subtype.val,
      fun U ↦ GrothendieckTopology.superset_covering _ ?_ (h U), fun V ↦ ?_⟩⟩
  · rintro W f ⟨j, ⟨g⟩⟩
    obtain ⟨I, hI, h⟩ := h j
    have := Fintype.ofFinite I
    obtain ⟨e, he⟩ := (nonempty_over_iso_free_iff (M := F)).1 h
    exact ⟨_, _, (he.restrict g).reindex (Fintype.equivFin I).symm⟩
  · exact fun W f hf ↦ ⟨⟨W, hf⟩, ⟨𝟙 W⟩⟩
  · obtain ⟨n, e, he⟩ := V.2
    exact ⟨ULift (Fin n), inferInstance, (nonempty_over_iso_free_iff (M := F)).2
      ⟨_, he.reindex Equiv.ulift⟩⟩

/-- A sheaf is free of finite rank over an object of the pro-étale site if and only if its inverse
image is. -/
theorem nonempty_over_iff_pullback (V : X.ProEt) (I : Type (u + 1)) [Finite I] :
    Nonempty (F.over V ≅ SheafOfModules.free I) ↔
      Nonempty ((AdicSheaf.pullback ℓ V.hom).obj F ≅ SheafOfModules.free I) := by
  have := Fintype.ofFinite I
  refine (nonempty_over_iso_free_iff (M := F) (V := V)).trans
    ((nonempty_restriction_iso_free_iff V).symm.trans ?_)
  exact ((restrictionIsoPullback ℓ V.hom).app F).isoCongrLeft.nonempty_congr

/-- A sheaf is lisse if and only if its inverse images along the members of a weakly étale covering
are free of finite rank. -/
theorem isLisse_iff_pullback : F.IsLisse ↔
    ∃ (J : Type (u + 1)) (V : J → X.ProEt), (Scheme.ProEt.topology X).CoversTop V ∧
      ∀ j, ∃ (I : Type (u + 1)) (_ : Finite I),
        Nonempty ((AdicSheaf.pullback ℓ (V j).hom).obj F ≅ SheafOfModules.free I) :=
  exists₂_congr fun _ V ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ exists₂_congr fun I _ ↦
    nonempty_over_iff_pullback (V j) I

/-- The base change of a cover of the pro-étale site is a cover. -/
theorem coversTop_proEtBaseChange (f : Y ⟶ X) {J : Type*} {V : J → X.ProEt}
    (hV : (Scheme.ProEt.topology X).CoversTop V) :
    (Scheme.ProEt.topology Y).CoversTop fun j ↦ (proEtBaseChange f).obj (V j) := by
  have hT : IsTerminal (⊤_ X.ProEt) := terminalIsTerminal
  rw [GrothendieckTopology.coversTop_iff_of_isTerminal _ _ (hT.isTerminalObj (proEtBaseChange f))]
  refine GrothendieckTopology.superset_covering _ ?_
    ((CoverPreserving.of_isContinuous (proEtBaseChange f) _ _).cover_preserve
      (hV (⊤_ X.ProEt)))
  rintro W _ ⟨V', g, h, ⟨j, ⟨a⟩⟩, rfl⟩
  exact ⟨j, ⟨h ≫ (proEtBaseChange f).map a⟩⟩

/-- If a sheaf is free on `V`, its inverse image along `f` is free on the base change of `V`. -/
theorem nonempty_pullback_iso_free (f : Y ⟶ X) {V : X.ProEt} {I : Type (u + 1)}
    (h : Nonempty ((AdicSheaf.pullback ℓ V.hom).obj F ≅ SheafOfModules.free I)) :
    Nonempty ((AdicSheaf.pullback ℓ ((proEtBaseChange f).obj V).hom).obj
      ((AdicSheaf.pullback ℓ f).obj F) ≅ SheafOfModules.free I) := by
  obtain ⟨e⟩ := h
  have h₁ : ((proEtBaseChange f).obj V).hom ≫ f = proEtBaseChangeFst f V ≫ V.hom :=
    pullback.condition.symm
  exact ⟨(AdicSheaf.pullbackComp ℓ ((proEtBaseChange f).obj V).hom f).app F ≪≫
    eqToIso (congrArg (fun g ↦ (AdicSheaf.pullback ℓ g).obj F) h₁) ≪≫
    (AdicSheaf.pullbackComp ℓ (proEtBaseChangeFst f V) V.hom).symm.app F ≪≫
    (AdicSheaf.pullback ℓ (proEtBaseChangeFst f V)).mapIso e ≪≫ pullbackFreeIso _ I⟩

/-- Inverse images of lisse sheaves are lisse. -/
theorem AdicSheaf.IsLisse.pullback (hF : F.IsLisse) (f : Y ⟶ X) :
    ((AdicSheaf.pullback ℓ f).obj F).IsLisse := by
  rw [isLisse_iff_pullback] at hF ⊢
  obtain ⟨J, V, hV, h⟩ := hF
  refine ⟨J, _, coversTop_proEtBaseChange f hV, fun j ↦ ?_⟩
  obtain ⟨I, hI, h⟩ := h j
  exact ⟨I, hI, nonempty_pullback_iso_free f h⟩

section Exact

variable {S : ShortComplex (AdicSheaf ℓ X)}

/-- Extensions of lisse sheaves are lisse. -/
theorem AdicSheaf.IsLisse.of_shortExact (hS : S.ShortExact) (h₁ : S.X₁.IsLisse)
    (h₃ : S.X₃.IsLisse) : S.X₂.IsLisse := by
  rw [isLisse_iff_forall_mem] at *
  have := hS.epi_g
  refine fun U ↦ (Scheme.ProEt.topology X).transitive (h₃ U) _ fun V f ⟨n, e, he⟩ ↦ ?_
  obtain ⟨T, hT, h⟩ := exists_local_lift_family S.g e
  refine (Scheme.ProEt.topology X).superset_covering ?_
    ((Scheme.ProEt.topology X).intersection_covering hT (h₁ V))
  rintro W g ⟨hg, m, a, ha⟩
  obtain ⟨b, hb⟩ := h g hg
  exact ⟨_, _, (isLocalBasis_of_shortExact hS ha ((funext hb : _ = _) ▸ he.restrict g)).reindex
    finSumFinEquiv.symm⟩

/-- The kernel of an epimorphism of lisse sheaves is lisse. -/
theorem AdicSheaf.IsLisse.kernel_of_epi (hS : S.ShortExact) (h₂ : S.X₂.IsLisse)
    (h₃ : S.X₃.IsLisse) : S.X₁.IsLisse := by
  rw [isLisse_iff_forall_mem] at *
  have := hS.mono_f
  have := hS.epi_g
  refine fun U ↦ (Scheme.ProEt.topology X).transitive
    ((Scheme.ProEt.topology X).intersection_covering (h₂ U) (h₃ U)) _ ?_
  rintro V f ⟨⟨m, t, ht⟩, n, e, he⟩
  obtain ⟨T, hT, h⟩ := exists_local_lift_family S.g e
  refine (Scheme.ProEt.topology X).transitive hT _ fun W g hg ↦ ?_
  obtain ⟨s, hs⟩ := h g hg
  have ht := ht.restrict g
  have he := he.restrict g
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin m) _, ∀ k, Fintype.linearCombination _ _ (B k) = s k :=
    Classical.skolem.1 fun k ↦ ht.bijective.2 (s k)
  choose W' q c hw h' using fun w ↦ ht.exists_extend B w (linearIndependent_map_of_basis
    (coefficientEval W w) (S.g.val.app (op W)).hom he.bijective fun k ↦ by
      rw [hB]
      exact hs k)
  refine mem_topology_of_opens W' (fun w ↦ ⟨w, hw w⟩) _ fun w ↦ ?_
  obtain ⟨a, ha⟩ := exists_isLocalBasis_kernel hS.exact
    (s := fun k ↦ S.X₂.val.restrictₛₗ (proEtOpenι W (W' w)).op (s k))
    (t := fun k ↦ S.X₂.val.restrictₛₗ (proEtOpenι W (W' w)).op
      (S.X₂.val.restrictₛₗ g.op (t (c w k)))) (by
      convert h' w using 1
      exact funext (Sum.rec (fun k ↦ congrArg _ (hB k).symm) fun _ ↦ rfl)) (by
      convert he.restrict (proEtOpenι W (W' w)) using 2 with k
      exact (app_restrict S.g _ (s k)).trans (congrArg _ (hs k)))
  exact ⟨_, a, ha⟩

end Exact

end ComparisonTheorems.GeometricCanonicalBasis
