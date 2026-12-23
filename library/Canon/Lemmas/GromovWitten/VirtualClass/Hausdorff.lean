/-
The moduli space of stable maps is Hausdorff.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FibreUnique
import Canon.Lemmas.GromovWitten.VirtualClass.ForgetMarks
import Canon.Lemmas.GromovWitten.VirtualClass.RegularValue
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Hausdorff

/-!
# The space of stable maps is Hausdorff

Two stable maps have three common regular values `q i`.  Their domains, marked by the fibres over
the points `q i`, are stable curves, and they determine the maps.  Another numbering of the fibres
changes the class of such a curve by one of finitely many homeomorphisms.  So the moduli space of
stable maps is Hausdorff, because that of stable curves is.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.RenumbersFibres`: permutations of the marks within the fibres.

## Main results

* `GromovWitten.FixedMaps.StableMap.t2Space_stableMaps`.
-/

open Function Set Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g n d : ℕ} {f f' : StableMap g n d} {q : Fin 3 → OnePoint ℂ}
  {C D : StableNodalCurve g (n + 3 * d)} {σ : Equiv.Perm (Fin (n + 3 * d))}

/-- A permutation **renumbers the fibres** when it keeps the first `n` labels and each of the three
blocks of `d` labels that follow. -/
def RenumbersFibres (σ : Equiv.Perm (Fin (n + 3 * d))) : Prop :=
  (∀ i, σ (Fin.castAdd (3 * d) i) = Fin.castAdd (3 * d) i) ∧
    ∀ i, range (fun j => σ (Fin.natAdd n (finProdFinEquiv (i, j)))) =
      range fun j => Fin.natAdd n (finProdFinEquiv (i, j))

/-- When the fibres are renumbered they still are the fibres. -/
theorem IsFibreCurve.of_keepsMarks (h : IsFibreCurve f q C) (hσ : RenumbersFibres σ)
    (hD : KeepsMarks C σ D) : IsFibreCurve f q D := by
  obtain ⟨e, h1, h2, h3⟩ := h
  obtain ⟨ε, hε, hm⟩ := hD
  refine ⟨biholTrans ε e, ?_, fun i => ?_, fun i => ?_⟩
  · rw [← h1, ← hε, ← image_comp]
    exact congrArg (· '' _) (funext fun z => by rw [comp_apply, Sym2.map_map]; rfl)
  · exact (congrArg e.toEquiv ((hm _).trans (congrArg C.mark (hσ.1 i)))).trans (h2 i)
  · calc f.toFun ⁻¹' {q i}
      _ = (fun k => e.toEquiv (C.mark k)) '' range fun j => Fin.natAdd n (finProdFinEquiv (i, j)) :=
        (h3 i).trans (range_comp (fun k => e.toEquiv (C.mark k)) _)
      _ = _ := by
        rw [← hσ.2 i, ← range_comp]
        exact congrArg range (funext fun j => congrArg e.toEquiv (hm _).symm)

/-- A bijection of two marked curves that respects the first marks and the three fibres permutes the
marks. -/
theorem exists_renumbersFibres {E : D.carrier ≃ C.carrier}
    (hmark : ∀ i, E (D.mark (Fin.castAdd (3 * d) i)) = C.mark (Fin.castAdd (3 * d) i))
    (hfib : ∀ i, range (fun j => E (D.mark (Fin.natAdd n (finProdFinEquiv (i, j))))) =
      range fun j => C.mark (Fin.natAdd n (finProdFinEquiv (i, j)))) :
    ∃ σ : Equiv.Perm (Fin (n + 3 * d)), RenumbersFibres σ ∧ ∀ k, E (D.mark k) = C.mark (σ k) := by
  have hτ : ∀ k, ∃ l, C.mark l = E (D.mark k) := by
    refine Fin.addCases (fun i => ⟨_, (hmark i).symm⟩) fun k => ?_
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨j', hj'⟩ := (hfib i).subset ⟨j, rfl⟩
    exact ⟨_, hj'⟩
  choose τ hτ using hτ
  have hinj : Injective τ := fun k l hkl => D.injective_mark (E.injective
    ((hτ k).symm.trans ((congrArg C.mark hkl).trans (hτ l))))
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj),
    ⟨fun i => C.injective_mark ((hτ _).trans (hmark i)), fun i => ?_⟩, fun k => (hτ k).symm⟩
  refine C.injective_mark.image_injective ?_
  rw [← range_comp, ← range_comp]
  exact (congrArg range (funext fun j => hτ _)).trans (hfib i)

/-- The numberings of the fibres of isomorphic maps differ by a permutation. -/
theorem IsFibreCurve.exists_keepsMarks (h : IsFibreCurve f q C) (h' : IsFibreCurve f' q D)
    (hf : f.toModuli = f'.toModuli) : ∃ σ, RenumbersFibres σ ∧ KeepsMarks C σ D := by
  obtain ⟨ε, hε⟩ := toModuli_eq_iff.1 hf.symm
  obtain ⟨e, h1, h2, h3⟩ := h
  obtain ⟨e', h1', h2', h3'⟩ := h'
  let E := biholTrans e' (biholTrans ε (biholSymm e))
  have hE : ∀ x, e.toEquiv (E.toEquiv x) = ε.toEquiv (e'.toEquiv x) := fun x =>
    e.toEquiv.apply_symm_apply _
  obtain ⟨σ, hσ, hσE⟩ := exists_renumbersFibres (E := E.toEquiv)
    (fun i => e.toEquiv.injective ((hE _).trans ((congrArg ε.toEquiv (h2' i)).trans
      ((hε.2.1 i).trans (h2 i).symm)))) fun i => by
    refine e.toEquiv.injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    refine Eq.trans ?_ (h3 i)
    refine (congrArg range (funext fun j => hE _)).trans ?_
    refine (range_comp ε.toEquiv fun j => e'.toEquiv
      (D.mark (Fin.natAdd n (finProdFinEquiv (i, j))))).trans ?_
    rw [← h3' i]
    ext x
    rw [ε.toEquiv.image_eq_preimage_symm, mem_preimage, mem_preimage, mem_preimage]
    rw [← hε.2.2, ε.toEquiv.apply_symm_apply]
  refine ⟨σ, hσ, E, (Sym2.map.injective e.toEquiv.injective).image_injective ?_, hσE⟩
  rw [h1, ← hε.1, ← h1', ← image_comp, ← image_comp]
  refine congrArg (· '' _) (funext fun z => ?_)
  rw [comp_apply, comp_apply, Sym2.map_map, Sym2.map_map]
  exact congrArg (Sym2.map · z) (funext hE)

/-- Permutations of the marks act on the classes of stable curves. -/
theorem keepsMarks_iff {m : ℕ} {E D : StableNodalCurve g m} {π : Equiv.Perm (Fin m)} :
    KeepsMarks E π D ↔ relabelMap g π.symm (.mk E) = .mk D := by
  refine ⟨KeepsMarks.relabelMap_eq, fun h => ?_⟩
  obtain ⟨D', hD', e, he, hem⟩ := exists_presented_relabelMap (isPresented_self E) π.symm
  obtain ⟨δ, hδ⟩ := mk_eq_mk_iff.1 (h.symm.trans hD')
  refine ⟨biholTrans δ (biholSymm e), ?_, fun i => ?_⟩
  · refine (Sym2.map.injective e.toEquiv.injective).image_injective ?_
    rw [he, ← hδ.1, ← image_comp]
    refine congrArg (· '' _) (funext fun z => ?_)
    rw [comp_apply, Sym2.map_map]
    exact congrArg (Sym2.map · z) (funext fun x => e.toEquiv.apply_symm_apply _)
  · exact e.toEquiv.symm_apply_eq.2 ((hδ.2 i).symm.trans (hem i))

/-- The stable maps whose domain, marked by three fibres, has its class in an open set are an open
set. -/
theorem isOpen_setOf_isFibreCurve (hq : Injective q)
    {O : Set (StableNodalCurve.Moduli g (n + 3 * d))} (hO : IsOpen O) :
    IsOpen {x : Moduli g n d | ∃ f C, toModuli f = x ∧ IsFibreCurve f q C ∧
      StableNodalCurve.Moduli.mk C ∈ O} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, O, hq, hO, rfl⟩

/-- Two stable maps have three common regular values. -/
theorem exists_common_isRegularValue (f f' : StableMap g n d) :
    ∃ q : Fin 3 → OnePoint ℂ, Injective q ∧
      ∀ i, f.IsRegularValue (q i) ∧ f'.IsRegularValue (q i) := by
  let u := (f.finite_not_isRegularValue.union
    f'.finite_not_isRegularValue).infinite_compl.natEmbedding
  refine ⟨fun i => u i, fun i j h => ?_, fun i => ?_⟩
  · exact Fin.val_injective (u.injective (Subtype.val_injective h))
  · simpa using (u i).2

/-- **The moduli space of stable maps is Hausdorff.** -/
theorem t2Space_stableMaps (hd : 0 < d) : T2Space (Moduli g n d) := by
  refine ⟨Quotient.ind fun f => Quotient.ind fun f' hff => ?_⟩
  obtain ⟨q, hq, hqf⟩ := exists_common_isRegularValue f f'
  obtain ⟨C, hC⟩ := f.exists_isFibreCurve hd hq fun i => (hqf i).1
  obtain ⟨D, hD⟩ := f'.exists_isFibreCurve hd hq fun i => (hqf i).2
  have := t2Space g (n + 3 * d)
  choose U V hU hV hCU hDV hUV using fun σ : {σ : Equiv.Perm (Fin (n + 3 * d)) //
      RenumbersFibres σ} => t2_separation fun h : relabelMap g σ.1.symm (.mk C) = .mk D =>
    hff ((hC.of_keepsMarks σ.2 (keepsMarks_iff.2 h)).toModuli_eq hq hd hD rfl)
  have hO : IsOpen (⋂ σ, relabelMap g σ.1.symm ⁻¹' U σ) := isOpen_iInter_of_finite fun σ =>
    (hU σ).preimage (relabelMap g σ.1.symm).continuous
  refine ⟨_, _, isOpen_setOf_isFibreCurve hq hO,
    isOpen_setOf_isFibreCurve hq (isOpen_iInter_of_finite hV),
    ⟨f, C, rfl, hC, mem_iInter.2 hCU⟩, ⟨f', D, rfl, hD, mem_iInter.2 hDV⟩, ?_⟩
  rw [disjoint_left]
  rintro _ ⟨f₁, C₁, rfl, hC₁, hU₁⟩ ⟨f₂, D₁, h, hD₁, hV₁⟩
  obtain ⟨σ, hσ, hk⟩ := hC₁.exists_keepsMarks hD₁ h.symm
  exact disjoint_left.1 (hUV ⟨σ, hσ⟩) (mem_iInter.1 hU₁ ⟨σ, hσ⟩)
    (keepsMarks_iff.1 hk ▸ mem_iInter.1 hV₁ ⟨σ, hσ⟩)

end GromovWitten.FixedMaps.StableMap
