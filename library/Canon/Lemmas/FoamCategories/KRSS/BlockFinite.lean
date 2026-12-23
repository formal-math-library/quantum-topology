import Canon.Lemmas.FoamCategories.KRSS.BlockVanishing
import Canon.Lemmas.Soergel.Yified.ReducedFinite

/-!
# Finiteness of reduced block homology

Over a Noetherian ring, if the right action of every variable carries the cycles of the block of a
right finite complex into the boundaries, then its reduced block homology is finite in every
tridegree and vanishes in all but finitely many.

## Main results

* `FoamCat.finite_reducedBlockHomology`.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction KnotsQuivers

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (r : ℕ)

/-- The homology of the block in all tridegrees at once. -/
abbrev TotalBlockHomology : Type :=
  ↥(totalBlockCycles M r) ⧸ (blockBoundaries M r).submoduleOf (totalBlockCycles M r)

/-- The part of one tridegree of a class of Hochschild cohomology. -/
def blockProj (d : ℤ × ℤ × ℤ) : Module.End k (M.HochschildTotal (outsideBlock n r)) :=
  Internal.proj (fun d : ℤ × ℤ × ℤ => M.hochschildPiece (outsideBlock n r) d.1 d.2.1 d.2.2)
    (M.isInternal_hochschildPiece (outsideBlock n r)) d

variable {M r}

/-- An operator of tridegree `(2, 0, 0)` commutes with the projections up to the degree. -/
theorem blockProj_hochschildEnd_of_degree {f : M.biCentralizer} (hf : IsBimodHom M M 2 0 f.1)
    (d : ℤ × ℤ × ℤ) (z : M.HochschildTotal (outsideBlock n r)) :
    blockProj M r (d.1 + 2, d.2.1, d.2.2) (M.hochschildEnd (outsideBlock n r) f z) =
      M.hochschildEnd (outsideBlock n r) f (blockProj M r d z) :=
  Internal.proj_apply_of_mapsTo _ _
    (Equiv.prodCongr (Equiv.addRight (2 : ℤ)) (Equiv.refl _)) (fun e v hv => by
      have h := hochschildHom_mem_hochschildPiece (outsideBlock n r) hf hv
      rw [add_zero] at h
      rwa [← hochschildHom_eq_hochschildEnd]) d z

/-- The projections preserve the invariant classes. -/
theorem blockProj_mem_blockInvariants (d : ℤ × ℤ × ℤ) {z : M.HochschildTotal (outsideBlock n r)}
    (hz : z ∈ blockInvariants M r) : blockProj M r d z ∈ blockInvariants M r := by
  refine (Submodule.mem_iInf _).mpr fun i => (Submodule.mem_iInf _).mpr fun hi => ?_
  have hdeg : IsBimodHom M M 2 0 (M.theta i) :=
    ⟨(mem_biHom_of_mem_biCentralizer (M.theta_mem_biCentralizer i)).1,
      (mem_biHom_of_mem_biCentralizer (M.theta_mem_biCentralizer i)).2,
      fun p q m hm => by rw [add_zero]; exact M.theta_mem i hm⟩
  rw [LinearMap.mem_ker, ← blockProj_hochschildEnd_of_degree (f := ⟨M.theta i, M.theta_mem_biCentralizer i⟩) hdeg,
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz i) hi), map_zero]

/-- The projections preserve the multiples of the first variable. -/
theorem blockProj_mem_blockMultiples (d : ℤ × ℤ × ℤ) {z : M.HochschildTotal (outsideBlock n r)}
    (hz : z ∈ blockMultiples M r) : blockProj M r d z ∈ blockMultiples M r := by
  suffices h : blockMultiples M r ≤ (blockMultiples M r).comap (blockProj M r d) from h hz
  refine iSup₂_le fun i hi => ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨a, j, b⟩ := d
  have hdeg : IsBimodHom M M 2 0 (M.xl i) :=
    ⟨(mem_biHom_of_mem_biCentralizer (xl_mem_biCentralizer M i)).1,
      (mem_biHom_of_mem_biCentralizer (xl_mem_biCentralizer M i)).2,
      fun p q m hm => by rw [add_zero]; exact M.xl_mem i p q m hm⟩
  have h := blockProj_hochschildEnd_of_degree (r := r) (f := ⟨M.xl i, xl_mem_biCentralizer M i⟩)
    hdeg (a - 2, j, b) w
  simp only [sub_add_cancel] at h
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
    ⟨blockProj M r (a - 2, j, b) w, blockProj_mem_blockInvariants _ hw, h.symm⟩)

/-- The differential shifts the projections by one in homological degree. -/
theorem blockProj_hochschildDifferential (d : ℤ × ℤ × ℤ)
    (z : M.HochschildTotal (outsideBlock n r)) :
    blockProj M r (d.1, d.2.1, d.2.2 + 1) (M.hochschildDifferential (outsideBlock n r) z) =
      M.hochschildDifferential (outsideBlock n r) (blockProj M r d z) :=
  Internal.proj_apply_of_mapsTo
    (fun d : ℤ × ℤ × ℤ => M.hochschildPiece (outsideBlock n r) d.1 d.2.1 d.2.2)
    (M.isInternal_hochschildPiece (outsideBlock n r))
    (f := M.hochschildDifferential (outsideBlock n r))
    (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))))
    (fun _ _ hv => M.hochschildDifferential_mem_hochschildPiece (outsideBlock n r) hv) d z

/-- The projections carry cycles to cycles of their tridegree. -/
theorem blockProj_mem_blockCycles (d : ℤ × ℤ × ℤ) {z : M.HochschildTotal (outsideBlock n r)}
    (hz : z ∈ totalBlockCycles M r) : blockProj M r d z ∈ blockCycles M r d.1 d.2.1 d.2.2 := by
  refine ⟨⟨Internal.proj_mem
    (fun d : ℤ × ℤ × ℤ => M.hochschildPiece (outsideBlock n r) d.1 d.2.1 d.2.2) _ d z,
    blockProj_mem_blockInvariants d hz.1⟩, ?_⟩
  change M.hochschildDifferential _ (blockProj M r d z) ∈ blockMultiples M r
  rw [← blockProj_hochschildDifferential]
  exact blockProj_mem_blockMultiples _ hz.2

/-- The projections preserve boundaries. -/
theorem blockProj_mem_blockBoundaries (d : ℤ × ℤ × ℤ) {z : M.HochschildTotal (outsideBlock n r)}
    (hz : z ∈ blockBoundaries M r) : blockProj M r d z ∈ blockBoundaries M r := by
  obtain ⟨_, ⟨u, hu, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a, j, b⟩ := d
  have h := blockProj_hochschildDifferential (r := r) (a, j, b - 1) u
  simp only [sub_add_cancel] at h
  rw [map_add, h]
  exact Submodule.add_mem_sup ⟨_, blockProj_mem_blockInvariants _ hu, rfl⟩
    (blockProj_mem_blockMultiples _ hy)

variable (M r) in
/-- The map from the homology in all tridegrees to that in one. -/
def totalBlockProj (d : ℤ × ℤ × ℤ) :
    TotalBlockHomology M r →ₗ[k] ReducedBlockHomology M r d.1 d.2.1 d.2.2 :=
  Submodule.mapQ _ _ ((blockProj M r d).restrict fun _ hz => blockProj_mem_blockCycles d hz)
    fun _ hz => blockProj_mem_blockBoundaries d hz

/-- The homology in all tridegrees surjects onto that in each. -/
theorem totalBlockProj_surjective (d : ℤ × ℤ × ℤ) :
    Function.Surjective (totalBlockProj M r d) := fun x => by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  refine ⟨Submodule.Quotient.mk ⟨v, hv.1.2, hv.2⟩, congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
  exact Internal.proj_of_mem
    (fun d : ℤ × ℤ × ℤ => M.hochschildPiece (outsideBlock n r) d.1 d.2.1 d.2.2) _ hv.1.1

/-- If the right action of every variable carries the cycles of the block of a right finite
complex into the boundaries, the homology in all tridegrees is finite. -/
theorem moduleFinite_totalBlockHomology [IsNoetherianRing k] (hM : M.IsRightFinite)
    (h0 : ∀ i, ∀ z ∈ totalBlockCycles M r,
      M.hochschildEnd (outsideBlock n r) ⟨M.xr i, xr_mem_biCentralizer M i⟩ z ∈
        blockBoundaries M r) :
    Module.Finite k (TotalBlockHomology M r) := by
  classical
  set S := outsideBlock n r
  obtain ⟨G, hG, hgen⟩ := hM
  let A : Fin n → Module.End k (M.KoszulCochains S) := fun i => M.componentwise S (M.xr i)
  let G' : Set (M.KoszulCochains S) := ⋃ I, (fun g => Pi.single I g) '' G
  have hgen' : ∀ P : Submodule k (M.KoszulCochains S), G' ⊆ P →
      (∀ i, ∀ v ∈ P, A i v ∈ P) → P = ⊤ := fun P hP hx => eq_top_iff.mpr fun φ _ => by
    rw [← Finset.univ_sum_single φ]
    refine sum_mem fun I _ => ?_
    have h : P.comap (LinearMap.single k (fun _ => M.carrier) I) = ⊤ := by
      refine hgen _ (fun g hg => hP (Set.mem_iUnion.mpr ⟨I, g, hg, rfl⟩)) fun i v hv => ?_
      have h := hx i _ hv
      have he : A i (Pi.single I v) = Pi.single I (M.xr i v) := funext fun J =>
        Pi.apply_single (fun _ => M.xr i) (fun _ => map_zero _) I v J
      change A i (Pi.single I v) ∈ P at h
      rw [he] at h
      exact h
    exact h.ge (Submodule.mem_top (x := φ I))
  let c : ↥(LinearMap.ker (M.koszulOn S)) →ₗ[k] M.HochschildTotal S :=
    ((M.koszulBoundaries S).submoduleOf (LinearMap.ker (M.koszulOn S))).mkQ
  let C : Submodule k ↥(LinearMap.ker (M.koszulOn S)) := (totalBlockCycles M r).comap c
  let e : ∀ i, Module.End k ↥(LinearMap.ker (M.koszulOn S)) := fun i =>
    (M.componentwise S (M.xr i)).restrict fun φ hφ => mem_stabilizer_ker
      (M.commute_componentwise_koszulOn S (xr_mem_biCentralizer M i)).eq.symm φ hφ
  have hC : ∀ i φ, φ ∈ C → e i φ ∈ C := fun i φ hφ => by
    refine ⟨hochschildEnd_mem_blockInvariants ⟨M.xr i, xr_mem_biCentralizer M i⟩ hφ.1, ?_⟩
    change M.hochschildDifferential S (M.hochschildEnd S ⟨M.xr i, xr_mem_biCentralizer M i⟩
      (c φ)) ∈ blockMultiples M r
    rw [show M.hochschildDifferential S (M.hochschildEnd S ⟨M.xr i, xr_mem_biCentralizer M i⟩
      (c φ)) = M.hochschildEnd S ⟨M.xr i, xr_mem_biCentralizer M i⟩
        (M.hochschildDifferential S (c φ)) from LinearMap.congr_fun ((show Commute
          (⟨M.d, d_mem_biCentralizer M⟩ : M.biCentralizer) ⟨M.xr i, xr_mem_biCentralizer M i⟩ from
            Subtype.ext (M.d_xr i)).map (M.hochschildEnd S)).eq (c φ)]
    exact hochschildEnd_mem_blockMultiples _ hφ.2
  let ψ : ↥C →ₗ[k] TotalBlockHomology M r :=
    ((blockBoundaries M r).submoduleOf (totalBlockCycles M r)).mkQ ∘ₗ c.restrict fun _ hφ => hφ
  refine moduleFinite_of_comp_eq_zero (Z := ↥C) A (fun i j => ?_) (G := G')
    (Set.finite_iUnion fun I => hG.image _) hgen' (fun i => (e i).restrict (hC i))
    ((LinearMap.ker (M.koszulOn S)).subtype ∘ₗ C.subtype)
    (Subtype.val_injective.comp Subtype.val_injective) (fun i z => rfl) ψ ?_ fun i φ =>
      (Submodule.Quotient.mk_eq_zero _).mpr (h0 i _ φ.2)
  · exact ((show Commute (M.xr i : Module.End k M.carrier) (M.xr j) from M.xr_comm i j).map
      (M.componentwise S)).eq
  · intro x
    obtain ⟨⟨q, hq⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨⟨φ, hq⟩, rfl⟩

/-- If the right action of every variable carries the cycles of the block of a right finite
complex into the boundaries, the reduced block homology is finite in every tridegree and lives in
finitely many. -/
theorem finite_reducedBlockHomology [IsNoetherianRing k] (hM : M.IsRightFinite)
    (h0 : ∀ i, ∀ z ∈ totalBlockCycles M r,
      M.hochschildEnd (outsideBlock n r) ⟨M.xr i, xr_mem_biCentralizer M i⟩ z ∈
        blockBoundaries M r) :
    (∀ a j b, Module.Finite k (ReducedBlockHomology M r a j b)) ∧
      {x : ℤ × ℤ × ℤ | Nontrivial (ReducedBlockHomology M r x.1 x.2.1 x.2.2)}.Finite := by
  classical
  have := moduleFinite_totalBlockHomology hM h0
  refine ⟨fun a j b => Module.Finite.of_surjective _ (totalBlockProj_surjective (a, j, b)), ?_⟩
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := k) (M := TotalBlockHomology M r)
  have hsupp : ∀ g : TotalBlockHomology M r, ∃ s : Finset (ℤ × ℤ × ℤ),
      ∀ d ∉ s, totalBlockProj M r d g = 0 := fun g => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ g
    obtain ⟨s, hs⟩ := Internal.exists_finset_sum_proj
      (fun d : ℤ × ℤ × ℤ => M.hochschildPiece (outsideBlock n r) d.1 d.2.1 d.2.2)
      (M.isInternal_hochschildPiece (outsideBlock n r)) v.1
    refine ⟨s, fun d hd => ?_⟩
    refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_zero _)
    change blockProj M r d v.1 = 0
    refine (congrArg (blockProj M r d) hs).trans ?_
    rw [map_sum]
    exact Finset.sum_eq_zero fun e he => Internal.proj_of_mem_ne
      (fun d : ℤ × ℤ × ℤ => M.hochschildPiece (outsideBlock n r) d.1 d.2.1 d.2.2) _
      (show d ≠ e from fun hde => hd (hde.symm ▸ he))
      (Internal.proj_mem (fun d : ℤ × ℤ × ℤ => M.hochschildPiece (outsideBlock n r) d.1 d.2.1 d.2.2)
        _ e v.1)
  choose s hs using hsupp
  refine (G.biUnion s).finite_toSet.subset fun d hd => ?_
  by_contra hnot
  simp only [Finset.coe_biUnion, Set.mem_iUnion, not_exists] at hnot
  have hzero : totalBlockProj M r d = 0 := LinearMap.ext_on hG fun g hg => by
    simpa using hs g d (fun h => hnot g hg h)
  obtain ⟨x, hx⟩ := @exists_ne _ hd (0 : ReducedBlockHomology M r d.1 d.2.1 d.2.2)
  obtain ⟨y, rfl⟩ := totalBlockProj_surjective d x
  exact hx (by rw [hzero, LinearMap.zero_apply])

end FoamCat
