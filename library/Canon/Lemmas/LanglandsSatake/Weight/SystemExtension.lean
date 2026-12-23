import Canon.CategoryTheory.Linear.Semisimple
import Canon.Lemmas.LanglandsSatake.Weight.BoundaryExtension
import Canon.Lemmas.LanglandsSatake.Weight.ClosedExtension
import Canon.Lemmas.LanglandsStatement.Satake.SemisimpleLevel

/-!
# Intersection cohomology modules in a semisimple Satake category extend from their open part

At the levels the extensions of the modules `IC_m` from the complement of the boundary of their
cell form a stable system, as extension from an open commutes with closed pushforward, and `IC_m`
maps to it. When the Satake category is semisimple this map has a retraction, so at a high level,
hence at every level of `t^m`, the module `IC_m` is its extension.

## Main results

* `LanglandsSatake.bijective_restriction_of_isSemisimpleCategory`
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement Opposite TopologicalSpace

namespace LanglandsSatake

section Generic

section Space

variable {X : AlgebraicGeometry.Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {W : X.Opens}

/-- Extension from an open inverts the maps invertible over it. -/
theorem isIso_extendFromOpen_map {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    [IsIso ((SheafOfModules.overFunctor R W).map f)] :
    IsIso ((extendFromOpen W R).map f) := by
  let F := SheafOfModules.overFunctor R W
  let η := extendFromOpenUnit W R
  have : IsIso (F.map (η.app M)) := isIso_over_extendFromOpenUnit
  have : IsIso (F.map (η.app N)) := isIso_over_extendFromOpenUnit
  have : IsIso (F.map ((extendFromOpen W R).map f)) := by
    refine IsIso.of_isIso_fac_left (f := F.map (η.app M))
      (h := F.map f ≫ F.map (η.app N)) ?_
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (η.naturality f).symm
  exact isIso_of_isIso_over (bijective_restriction_extendFromOpen W)
    (bijective_restriction_extendFromOpen W) _

end Space

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- Closed pushforward keeps being invertible over an open. -/
theorem isIso_over_pushforwardDModule {W : Y.left.Opens}
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N)
    [IsIso ((SheafOfModules.overFunctor (differentialOperatorSheaf X) (g.left ⁻¹ᵁ W)).map f)] :
    IsIso ((SheafOfModules.overFunctor (differentialOperatorSheaf Y) W).map
      ((pushforwardDModule g).map f)) := by
  let G := pushforwardDModule g
  let F := SheafOfModules.overFunctor (differentialOperatorSheaf X) (g.left ⁻¹ᵁ W)
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion g
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion g
  have := F.map_mono (kernel.ι f)
  have := F.map_epi (cokernel.π f)
  have hk : IsZero (F.obj (kernel f)) := by
    refine (IsZero.iff_id_eq_zero _).2 ((cancel_mono (F.map (kernel.ι f))).1 ?_)
    rw [zero_comp, Category.id_comp, ← cancel_mono (F.map f), ← F.map_comp, kernel.condition,
      F.map_zero, zero_comp]
  have hc : IsZero (F.obj (cokernel f)) := by
    refine (IsZero.iff_id_eq_zero _).2 ((cancel_epi (F.map (cokernel.π f))).1 ?_)
    rw [comp_zero, Category.comp_id, ← cancel_epi (F.map f), ← F.map_comp, cokernel.condition,
      F.map_zero, comp_zero]
  let F' := SheafOfModules.overFunctor (differentialOperatorSheaf Y) W
  exact isIso_over_of_isZero (G.map f)
    ((((SheafOfModules.isZero_over_iff _).2 ((isZeroOn_pushforwardDModule_iff g _).2
      ((SheafOfModules.isZero_over_iff _).1 hk))).of_iso
        (F'.mapIso (PreservesKernel.iso G f).symm)))
    ((((SheafOfModules.isZero_over_iff _).2 ((isZeroOn_pushforwardDModule_iff g _).2
      ((SheafOfModules.isZero_over_iff _).1 hc))).of_iso
        (F'.mapIso (PreservesCokernel.iso G f).symm)))

/-- Closed pushforward of an extension from `g⁻¹ W` is an extension from `W`: the map of the
extension is invertible over `W` and the pushforward is determined there. -/
theorem isIso_over_and_isIso_unit_pushforward {W : Y.left.Opens} [QuasiCompact W.ι]
    {W' : X.left.Opens} [QuasiCompact W'.ι] (h : g.left ⁻¹ᵁ W = W')
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M) :
    IsIso ((SheafOfModules.overFunctor (differentialOperatorSheaf Y) W).map
      ((pushforwardDModule g).map
        ((extendFromOpenUnit W' (differentialOperatorSheaf X)).app M))) ∧
    IsIso ((extendFromOpenUnit W (differentialOperatorSheaf Y)).app
      ((pushforwardDModule g).obj ((extendFromOpen W' (differentialOperatorSheaf X)).obj M))) := by
  subst h
  have := isIso_over_extendFromOpenUnit (R := differentialOperatorSheaf X) (M := M)
    (W := g.left ⁻¹ᵁ W)
  exact ⟨isIso_over_pushforwardDModule g _,
    isIso_unit_of_bijective_restriction (bijective_restriction_pushforwardDModule g W
      (isQuasicoherentDModule_extendFromOpen_of_quasiCompact (g.left ⁻¹ᵁ W) hM)
      (bijective_restriction_extendFromOpen (g.left ⁻¹ᵁ W)))⟩

end Generic

attribute [local instance] LanglandsStatement.MatrixRealisation.smooth_latticeAmbient
  LanglandsStatement.MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

/-- The complement of the boundary of a Schubert cell. -/
abbrev offBoundary (n : ℕ) (m : X →+ ℤ) : (ρ.latticeAmbient n k).left.Opens :=
  ⟨(closure (closure (ρ.schubertCell P n m) \ ρ.schubertCell P n m))ᶜ,
    isClosed_closure.isOpen_compl⟩

include hG

/-- The complement of the boundary at a level is the preimage of that at the next one. -/
theorem preimage_offBoundary {n : ℕ} {m : X →+ ℤ} (hb : ρ.IsBounded n (P.loopPoint m)) :
    (ρ.ambientInclusion n k).left ⁻¹ᵁ offBoundary P ρ (n + 1) m = offBoundary P ρ n m := by
  have := ρ.isClosedImmersion_ambientInclusion n k
  have hemb := (ρ.ambientInclusion n k).left.isClosedEmbedding
  refine Opens.ext ?_
  rw [Scheme.Hom.coe_preimage, Opens.coe_mk, Opens.coe_mk, ρ.schubertCell_succ hG P hb, hemb.closure_image_eq,
    ← Set.image_sdiff hemb.injective, hemb.closure_image_eq, Set.preimage_compl,
    Set.preimage_image_eq _ hemb.injective]

/-- **In a semisimple Satake category `IC_m` extends from the complement of the boundary**: its
sections over an open are those over the part of the open off the boundary. -/
theorem bijective_restriction_of_isSemisimpleCategory
    (hss : IsSemisimpleCategory (ρ.SatakeCategory P)) {m : X →+ ℤ} (hm : P.IsDominant m)
    {N : ℕ} {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N m A) (V : (ρ.latticeAmbient N k).left.Opens) :
    Function.Bijective
      (A.val.map (homOfLE (inf_le_left : V ⊓ offBoundary P ρ N m ≤ V)).op) := by
  have : ∀ n, IsNoetherian (ρ.latticeAmbient n k).left := fun n => by
    have : IsLocallyNoetherian (ρ.latticeAmbient n k).left :=
      LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient n k).hom
    have : CompactSpace (ρ.latticeAmbient n k).left :=
      QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient n k).hom
    exact { }
  have hci : ∀ n, IsClosedImmersion (ρ.ambientInclusion n k).left := fun n =>
    ρ.isClosedImmersion_ambientInclusion n k
  have : ∀ n, (pushforwardDModule (ρ.ambientInclusion n k)).Faithful := fun n =>
    ⟨fun {_ _} _ _ h => (bijective_map_pushforwardDModule _ _ _).1 h⟩
  obtain ⟨B, hBs, hB⟩ := ρ.exists_isIntersectionCohomology_stableFrom hG P hm hA.1
  let R := fun n => differentialOperatorSheaf (ρ.latticeAmbient n k)
  let G := fun n => pushforwardDModule (ρ.ambientInclusion n k)
  let b := StableSystem.obj B.obj
  let η := fun n => (extendFromOpenUnit (offBoundary P ρ n m) (R n)).app (b n)
  have hpre : ∀ n, N ≤ n → (ρ.ambientInclusion n k).left ⁻¹ᵁ offBoundary P ρ (n + 1) m = offBoundary P ρ n m := fun n hn =>
    preimage_offBoundary hG P ρ (hB n hn).1
  have hstep := fun n (hn : N ≤ n) => isIso_over_and_isIso_unit_pushforward
    (ρ.ambientInclusion n k) (hpre n hn) (hB n hn).2.1.1.1
  let φ : ∀ n, N ≤ n → ((G n).obj ((extendFromOpen (offBoundary P ρ n m) (R n)).obj (b n)) ≅
      (extendFromOpen (offBoundary P ρ (n + 1) m) (R (n + 1))).obj (b (n + 1))) := fun n hn =>
    haveI := (hstep n hn).2
    haveI := (hstep n hn).1
    haveI := isIso_extendFromOpen_map (W := offBoundary P ρ (n + 1) m) ((G n).map (η n))
    @asIso _ _ _ _ _ (hstep n hn).2 ≪≫
      (asIso ((extendFromOpen (offBoundary P ρ (n + 1) m) (R (n + 1))).map ((G n).map (η n)))).symm ≪≫
        (extendFromOpen (offBoundary P ρ (n + 1) m) (R (n + 1))).mapIso (B.obj.iso n (hBs.trans hn))
  have hφ : ∀ n (hn : N ≤ n), (G n).map (η n) ≫ (φ n hn).hom =
      (B.obj.iso n (hBs.trans hn)).hom ≫ η (n + 1) := by
    intro n hn
    have h1 := (extendFromOpenUnit (offBoundary P ρ (n + 1) m) (R (n + 1))).naturality ((G n).map (η n))
    have h2 := (extendFromOpenUnit (offBoundary P ρ (n + 1) m) (R (n + 1))).naturality
      (B.obj.iso n (hBs.trans hn)).hom
    dsimp only [Functor.id_map] at h1 h2
    simp only [φ, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Functor.mapIso_hom]
    rw [reassoc_of% h1, IsIso.hom_inv_id_assoc]
    exact h2.symm
  let E : ρ.SatakeCategory P :=
    ⟨{ obj := fun n => (extendFromOpen (offBoundary P ρ n m) (R n)).obj (b n), start := N, iso := φ },
      N, fun n hn => isSatakeModule_extendFromOpen hG P ρ hm (hB n hn)⟩
  let f : StableSystem.compatibleFamilies k B.obj E.obj :=
    ⟨η, N, fun n hn _ _ => hφ n hn⟩
  have hfc : StableSystem.CompatibleFrom B.obj E.obj N f.1 := fun n hn _ _ => hφ n hn
  let u : B ⟶ E := ObjectProperty.homMk (StableSystemCat.germ f)
  have hu : u ≠ 0 := fun h => by
    refine StableSystemCat.germ_ne_zero (R := k) (A := B.obj) (B := E.obj) hBs le_rfl hfc ?_
      (congrArg (fun q => q.hom) h)
    intro h0
    change η N = 0 at h0
    obtain ⟨hq, hs⟩ := MatrixRealisation.IsIntersectionCohomology.isSimpleDModule hG P ρ hm
      (hB N le_rfl)
    refine Simple.not_isZero (⟨_, hq⟩ : DModule _) ((IsZero.iff_id_eq_zero _).2
      (ObjectProperty.hom_ext _ ?_))
    exact ((hB N le_rfl).2.2.2.1 _ hq
      ((SheafOfModules.isZero_over_iff _).1 (isZero_over_of_unit_eq_zero h0))).1 (𝟙 _)
  obtain ⟨s, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := hss.isSemisimpleObject E
  obtain ⟨j, hj⟩ : ∃ j, u ≫ e.inv ≫ c.π j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu
    calc u = u ≫ e.inv ≫ (∑ j, c.π j ≫ c.ι j) ≫ e.hom := by
          rw [show ∑ j, c.π j ≫ c.ι j = 𝟙 c.pt from IsBilimit.total hc, Category.id_comp,
            e.inv_hom_id, Category.comp_id]
      _ = 0 := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [reassoc_of% (hall j), zero_comp]
  have := hS j
  obtain ⟨l, hl, hSl⟩ := ρ.exists_isIntersectionCohomologySystem_of_simple hG P (S j)
  have := MatrixRealisation.isIso_of_ne_zero_intersectionCohomologySystem hG P ρ hm hl
    ⟨N, hB⟩ hSl hj
  let r : E ⟶ B := e.inv ≫ c.π j ≫ inv (u ≫ e.inv ≫ c.π j)
  have hur : u ≫ r = 𝟙 B := by
    rw [← IsIso.hom_inv_id (u ≫ e.inv ≫ c.π j)]
    simp only [r, Category.assoc]
  obtain ⟨a, ha⟩ := StableSystemCat.exists_eq_extendHom r.hom
  have htop : IsIso (η (N + a)) := by
    have hBa : StableSystem.start B.obj ≤ N + a := hBs.trans (Nat.le_add_right _ _)
    have hEa : StableSystem.start E.obj ≤ N + a := Nat.le_add_right N a
    obtain ⟨r', hr'⟩ := ha (N + a) (Nat.le_add_left _ _) hEa hBa
    refine isIso_unit_of_retraction (r := r') ?_
    refine StableSystemCat.extendHom_injective (R := k) hBa hBa ?_
    rw [← StableSystemCat.extendHom_comp hBa hEa hBa, StableSystemCat.extendHom_id, ← hr',
      ← StableSystemCat.germ_eq_extendHom hBa hEa fun n hn => hfc n (by omega)]
    exact congrArg (fun q => q.hom) hur
  have hall : ∀ i n, N ≤ n → n + i = N + a → IsIso (η n) := fun i => by
    induction i with
    | zero => intro n _ h; obtain rfl : n = N + a := by omega
              exact htop
    | succ i ih =>
      intro n hn h
      have := ih (n + 1) (by omega) (by omega)
      have : IsIso ((G n).map (η n)) := by
        rw [show (G n).map (η n) = ((B.obj.iso n (hBs.trans hn)).hom ≫ η (n + 1)) ≫
          (φ n hn).inv by rw [← hφ n hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]]
        infer_instance
      have : (G n).Full := ⟨fun {_ _} f => (bijective_map_pushforwardDModule _ _ _).2 f⟩
      exact isIso_of_fully_faithful (G n) (η n)
  have := hall a N le_rfl rfl
  obtain ⟨i⟩ := MatrixRealisation.IsIntersectionCohomology.nonempty_iso hG P ρ hm hA (hB N le_rfl)
  have : IsIso ((extendFromOpenUnit (offBoundary P ρ N m) (R N)).app A) := by
    exact IsIso.of_isIso_fac_right (f := (extendFromOpen (offBoundary P ρ N m) (R N)).map i.hom)
      (h := (i.hom ≫ η N : A ⟶ _)) ((extendFromOpenUnit (offBoundary P ρ N m) (R N)).naturality i.hom).symm
  exact bijective_restriction_of_isIso_unit A V

end LanglandsSatake

end
