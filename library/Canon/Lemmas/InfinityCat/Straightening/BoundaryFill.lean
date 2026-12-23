import Canon.Lemmas.InfinityCat.LeftStraighten.BoundaryValues
import Canon.Lemmas.InfinityCat.Straightening.BoundaryComparison
import Canon.Lemmas.InfinityCat.Straightening.CylinderFibration
import Canon.Lemmas.InfinityCat.Straightening.Extension
import Canon.Lemmas.InfinityCat.Straightening.Preserves

/-!
# Filling coCartesian families over the boundary of a simplex along transports

A coCartesian family over `S × ∂Δ[n + 1]` with transports of a coCartesian fibration along the
boundary of the chains out of `0`, preserving coCartesian edges, extends exactly to a coCartesian
family over `S × Δ[n + 1]` with transports along all chains out of `0` that extend the given ones
and preserve coCartesian edges.

The comparison with the last fibre defines a coCartesian cylinder over `S × Δ[n + 1]`, to which
the family over the boundary maps bijectively over the vertices; the family is extended along
this map and the transports are lifted from the cylinder.

## Main results

* `InfinityCat.Straightening.exists_family_of_boundary`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat.Straightening

open LeftStraighten

variable {S : SSet.{u}} {m : ℕ}

section Fill

variable {e' : Family (S ⊗ (∂Δ[m + 1] : SSet.{u}))}
  {f : Family.Hom (fillSource e')
    ((fillTarget e').pull (Family.zeroPart (lastIndicator S m)).ι)}

/-- An edge of the cylinder onto the last fibre is coCartesian when its part in the last fibre is
and, if it lies over the face opposite to the last vertex, its part in the family is. -/
theorem isCoCartesianEdge_fill (he' : IsCoCartesianFamily e')
    {t : (Family.cylinder f).total _⦋1⦌}
    (htop : IsCoCartesianEdge (lastFibre e').proj (((lastFibre e').pullMap _).app _
      ((Family.cylinderToTarget f).totalMap.app _ t)))
    (hbase : ∀ h : t ∈ (Family.cylinderZero f).obj (op ⦋1⦌), IsCoCartesianEdge e'.proj
      ((e'.pullMap _).app _ ((Family.cylinderBase f).app _ ⟨t, h⟩))) :
    IsCoCartesianEdge (Family.cylinder f).proj t := by
  refine isCoCartesianEdge_cylinder_of
    (IsCoCartesianEdge.of_isPullback (isPullback_pullMap (lastFibre e') _) htop) fun a ha ↦ ?_
  have ht : t ∈ (Family.cylinderZero f).obj (op ⦋1⦌) := by
    subst ha
    exact a.1.2
  refine IsCoCartesianEdge.of_isPullback (isPullback_pullMap e' (zeroPartToBoundary S m))
    ((congrArg (fun w ↦ IsCoCartesianEdge e'.proj ((e'.pullMap _).app _ w)) ?_).mp (hbase ht))
  refine congrArg ((Family.cylinderZeroIso f).totalMap.app _)
    (pullMap_cylinder_injective (Eq.trans ?_ ha.symm))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((Family.cylinder f).pullLift_pullMap
    (Family.zeroPart (lastIndicator S m)).ι
    (Subcomplex.lift ((Family.cylinderZero f).ι ≫ (Family.cylinder f).proj) (by
      rintro d _ ⟨t, rfl⟩; exact t.2)) (Family.cylinderZero f).ι rfl) (op ⦋1⦌)) ⟨t, ht⟩

/-- The map of families given by a map to the last fibre that preserves coCartesian edges
preserves them. -/
theorem isCoCartesianEdge_fillHom (he' : IsCoCartesianFamily e')
    {A : e'.total ⟶ (lastFibre e').total}
    (hAc : ∀ t, IsCoCartesianEdge e'.proj t →
      IsCoCartesianEdge (lastFibre e').proj (A.app (op ⦋1⦌) t))
    (hf : f.totalMap ≫ (fillTarget e').pullMap _ ≫ (lastFibre e').pullMap _ = e'.pullMap _ ≫ A)
    (a : (fillSource e').total _⦋1⦌) (ha : IsCoCartesianEdge (fillSource e').proj a) :
    IsCoCartesianEdge ((fillTarget e').pull (Family.zeroPart (lastIndicator S m)).ι).proj
      (f.totalMap.app _ a) := by
  refine IsCoCartesianEdge.of_isPullback (isPullback_pullMap (fillTarget e') _)
    (IsCoCartesianEdge.of_isPullback (isPullback_pullMap (lastFibre e') _) ?_)
  exact (congrArg (IsCoCartesianEdge (lastFibre e').proj)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋1⦌)) a)).mpr
    (hAc _ ((isCoCartesianEdge_app_iff_of_isPullback he' (isPullback_pullMap e' _) _).2 ha))

end Fill

/-- **Filling a family over the boundary**: transports along the boundary of the chains out of `0`
that preserve coCartesian edges extend to such transports along all of them in a coCartesian
family extending the given one. -/
theorem exists_family_of_boundary {n : ℕ} {e' : Family (S ⊗ (∂Δ[n + 1] : SSet.{u}))}
    (he' : IsCoCartesianFamily e') {X : SSet.{u}} {f : X ⟶ S} (hf : IsCoCartesianFibration f)
    (b : X ⊗ (out.boundaryChains.{u} n : SSet.{u}) ⟶ e'.total)
    (hb : b ≫ e'.proj ≫ S ◁ ∂Δ[n + 1].ι = f ⊗ₘ ((out.boundaryChains n).ι ≫ out.maxMap 0))
    (hbc : PreservesCoCartesian f e'.proj b)
    (hbij : ∀ {d : SimplexCategoryᵒᵖ} (t : e'.total.obj d),
      t.1.2.1 = stdSimplex.const (n + 1) 0 d →
        ∃! x, ∀ h, b.app d (x, ⟨out.single 0 d, h⟩) = t) :
    ∃ (e : Family (S ⊗ Δ[n + 1])) (h : e.pull (S ◁ ∂Δ[n + 1].ι) = e'), IsCoCartesianFamily e ∧
      ∃ ζ : X ⊗ out.{u} (0 : Fin (n + 2)) ⟶ e.total, ζ ≫ e.proj = f ⊗ₘ out.maxMap 0 ∧
        PreservesCoCartesian f e.proj ζ ∧
        X ◁ (out.boundaryChains n).ι ≫ ζ =
          b ≫ eqToHom (congrArg Family.total h.symm) ≫ e.pullMap (S ◁ ∂Δ[n + 1].ι) := by
  -- in the coordinates of the cube
  have hto : ∀ {d} (I : (out.{u} (0 : Fin (n + 2))).obj d),
      (out.ofCube (n + 1)).app d ((out.toCube (n + 1)).app d I) = I := fun {d} I ↦
    congrArg (fun φ : out.{u} (0 : Fin (n + 2)) ⟶ out 0 ↦ φ.app d I) (out.cubeIso (n + 1)).hom_inv_id
  have hof : Subcomplex.range ((subsetCube.boundary.{u} (n + 1)).ι ≫ out.ofCube (n + 1)) ≤
      out.boundaryChains n := by
    rintro d _ ⟨⟨t, ht⟩, rfl⟩
    refine (out.toCube_mem_boundary_iff _).1 ?_
    exact (congrArg (fun φ : subsetCube.{u} (n + 1) ⟶ subsetCube (n + 1) ↦ φ.app d t)
      (out.cubeIso (n + 1)).inv_hom_id).symm ▸ ht
  let k : (subsetCube.boundary.{u} (n + 1) : SSet.{u}) ⟶ (out.boundaryChains n : SSet.{u}) :=
    Subcomplex.lift _ hof
  have hempty : ∀ d, (k.app d ⟨subsetCube.mk (fun _ ↦ ∅) (fun _ _ _ ↦ subset_rfl),
      subsetCube.mem_boundary_iff.2 (Or.inl fun h ↦ Finset.univ_nonempty.ne_empty h.symm)⟩).1 = out.single 0 d :=
    fun d ↦ ofCube_empty d
  obtain ⟨A, hA, hAlast, hAc, w, hw, hwc, hwb⟩ := exists_boundary_comparison e' he' hf
    (X ◁ k ≫ b)
    (by
      rw [Category.assoc, hb, ← maxMap_ofCube]
      rfl)
    (hbc.whiskerLeft k)
    (fun {d} t ht ↦ by
      obtain ⟨x, hx, hu⟩ := hbij t ht
      refine ⟨x, fun h ↦ ?_, fun x' hx' ↦ hu x' fun h ↦ ?_⟩
      · exact (congrArg (fun I ↦ b.app d (x, I)) (Subtype.ext (hempty d))).trans
          (hx ((hempty d) ▸ (k.app d _).2))
      · exact (congrArg (fun I ↦ b.app d (x', I)) (Subtype.ext (hempty d).symm)).trans (hx' _))
  let w' : X ⊗ out.{u} (0 : Fin (n + 2)) ⟶ (lastFibre e').total := X ◁ out.toCube (n + 1) ≫ w
  have hwb' : X ◁ (out.boundaryChains n).ι ≫ w' = b ≫ A :=
    SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, I, hI⟩ ↦ by
      refine (congrArg (fun φ : X ⊗ (subsetCube.boundary.{u} (n + 1) : SSet.{u}) ⟶
        (lastFibre e').total ↦
          φ.app d (x, ⟨(out.toCube (n + 1)).app d I, (out.toCube_mem_boundary_iff I).2 hI⟩))
        hwb).trans ?_
      exact congrArg (fun J ↦ A.app d (b.app d (x, J))) (Subtype.ext (hto I))
  -- the cylinder
  obtain ⟨fH, hfH⟩ := exists_fillHom e' A hA
  have hG : IsCoCartesianFamily (Family.cylinder fH) :=
    isCoCartesianFamily_cylinder (he'.pull _) ((he'.pull _).pull _)
      (isCoCartesianEdge_fillHom he' hAc hfH)
  let π' : e'.total ⟶ S ⊗ Δ[n + 1] := e'.proj ≫ S ◁ ∂Δ[n + 1].ι
  obtain ⟨i, hi, hia, hib⟩ := exists_fillMap e' A hfH π' A (by rw [hA]; rfl) (Subcomplex.ι _) rfl rfl
  have hib' : ∀ {d} (t : e'.total.obj d) (ht : i.app d t ∈ (Family.cylinderZero fH).obj d),
      (e'.pullMap _).app d ((Family.cylinderBase fH).app d ⟨_, ht⟩) = t := fun {d} t ht ↦ by
    have e : (i.app d t).1 = π'.app d t :=
      congrArg (fun φ : e'.total ⟶ S ⊗ Δ[n + 1] ↦ φ.app d t) hi
    exact hib t (show π'.app d t ∈ (Family.zeroPart (lastIndicator S n)).obj d from e ▸ ht) ht
  obtain ⟨θ, hθ, hθb⟩ := exists_bijective_hom e' A hAlast i hi hia hib'
  have hθc : ∀ t, IsCoCartesianEdge e'.proj t →
      IsCoCartesianEdge ((Family.cylinder fH).pull (S ◁ ∂Δ[n + 1].ι)).proj
        (θ.totalMap.app _ t) := fun t ht ↦ by
    refine IsCoCartesianEdge.of_isPullback (isPullback_pullMap (Family.cylinder fH) _) ?_
    refine (congrArg (IsCoCartesianEdge (Family.cylinder fH).proj)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hθ (op ⦋1⦌)) t)).mpr
      (isCoCartesianEdge_fill he' ?_ fun h ↦ (hib' t h).symm ▸ ht)
    exact (congrArg (IsCoCartesianEdge (lastFibre e').proj)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hia (op ⦋1⦌)) t)).mpr (hAc t ht)
  -- transports into the cylinder
  let πK : X ⊗ out.{u} (0 : Fin (n + 2)) ⟶ S ⊗ Δ[n + 1] := f ⊗ₘ out.maxMap 0
  let K₀ := (Family.zeroPart (lastIndicator S n)).preimage πK
  have hK₀ : Subcomplex.range (K₀.ι ≫ snd _ _) ≤ out.boundaryChains n := by
    rintro d _ ⟨z, rfl⟩
    exact (out.toCube_mem_boundary_iff _).1 (out.mem_boundary_of_maxMap_mem_lastFace (I := z.1.2)
      ((mem_zeroPart_lastIndicator_iff (πK.app d z.1)).1 z.2))
  let toB : (K₀ : SSet.{u}) ⟶ X ⊗ (out.boundaryChains n : SSet.{u}) :=
    lift (K₀.ι ≫ fst _ _) (Subcomplex.lift (K₀.ι ≫ snd _ _) hK₀)
  have htoB : toB ≫ (X ◁ (out.boundaryChains n).ι) = K₀.ι := rfl
  have hw' : w' ≫ (lastFibre e').proj = πK ≫ fst _ _ := by
    rw [Category.assoc, hw]
    rfl
  obtain ⟨κ, hκ, hκa, hκb⟩ := exists_fillMap e' A hfH πK w' hw' (toB ≫ b)
    (by rw [Category.assoc, hb]; rfl)
    (by rw [Category.assoc, ← hwb', reassoc_of% htoB])
  have hmem : ∀ {d} (z : (X ⊗ out.{u} (0 : Fin (n + 2))).obj d),
      κ.app d z ∈ (Family.cylinderZero fH).obj d → z ∈ K₀.obj d := fun {d} z h ↦
    (congrArg (fun φ : X ⊗ out.{u} (0 : Fin (n + 2)) ⟶ S ⊗ Δ[n + 1] ↦
      φ.app d z ∈ (Family.zeroPart (lastIndicator S n)).obj d) hκ).mp h
  have hbκ : b ≫ i = (X ◁ (out.boundaryChains n).ι) ≫ κ := by
    refine fill_hom_ext e' ?_ ?_ fun {d} xI h₁ h₂ ↦ ?_
    · rw [Category.assoc, hi, Category.assoc, hκ]
      exact hb
    · rw [Category.assoc, hia, Category.assoc, hκa, hwb']
    · exact (hib' (b.app d xI) h₁).trans (hκb (xI.1, xI.2.1) (hmem _ h₂) h₂).symm
  have hκc : ∀ z, IsCoCartesianEdge f z.1 →
      IsCoCartesianEdge (Family.cylinder fH).proj (κ.app (op ⦋1⦌) z) := fun z hz ↦ by
    refine isCoCartesianEdge_fill he' ?_ fun h ↦ ?_
    · exact (congrArg (IsCoCartesianEdge (lastFibre e').proj)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hκa (op ⦋1⦌)) z)).mpr
          (hwc (z.1, (out.toCube (n + 1)).app _ z.2) hz)
    · exact (hκb z (hmem z h) h).symm ▸ hbc (toB.app _ ⟨z, hmem z h⟩) hz
  have := SSet.mono_whiskerLeft X (out.boundaryChains.{u} n).ι
  have := SSet.mono_whiskerLeft S (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  obtain ⟨E, hE, hEc, hlift⟩ := exists_extension (S ◁ ∂Δ[n + 1].ι) he' hG θ hθc hθb
  obtain ⟨ζ, hζ, hζb, hζc⟩ := hlift (X ◁ (out.boundaryChains n).ι) κ b (by rw [hθ, hbκ])
  exact ⟨E, hE, hEc, ζ, by rw [hζ, hκ], fun z hz ↦ hζc z (hκc z hz), hζb⟩

end InfinityCat.Straightening
