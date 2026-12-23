import Canon.KnotsQuivers.ColouredHomology
import Canon.Lemmas.Soergel.Yified.HochschildHom
import Canon.Lemmas.FoamCategories.KRSS.SymmetrizerFamily

/-!
# Invariance of reduced block homology

A homotopy equivalence of complexes of graded bimodules induces isomorphisms of their reduced
block homologies in every tridegree, so the reduced coloured homology does not depend on the
family of symmetrizers.

## Main results

* `FoamCat.reducedBlockHomologyEquiv`.
* `FoamCat.reducedBlockHomology_equiv_of_isSymmetrizerFamily`.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction KnotsQuivers

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}

/-- A map that intertwines two endomorphisms intertwines their actions on Hochschild
cohomology. -/
theorem hochschildHom_hochschildEnd (S : Finset (Fin n)) (f : biHom M N) (A : M.biCentralizer)
    (B : N.biCentralizer) (h : ∀ m, f.1 (A.1 m) = B.1 (f.1 m)) (z : M.HochschildTotal S) :
    hochschildHom S M N f (M.hochschildEnd S A z) =
      N.hochschildEnd S B (hochschildHom S M N f z) := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [Submodule.mkQ_apply, hochschildEnd_mk, hochschildHom_mk, hochschildHom_mk, hochschildEnd_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => h (v.1 I)))

variable (r : ℕ) {f : M.carrier →ₗ[k] N.carrier} (hf : f ∈ biHom M N)

/-- A map of bimodules preserves the invariant classes of the block. -/
theorem blockInvariants_map_le :
    (blockInvariants M r).map (hochschildHom (outsideBlock n r) M N ⟨f, hf⟩) ≤
      blockInvariants N r := by
  rintro _ ⟨z, hz, rfl⟩
  simp only [SetLike.mem_coe, blockInvariants, Submodule.mem_iInf, LinearMap.mem_ker] at hz ⊢
  intro i hi
  rw [← hochschildHom_hochschildEnd _ ⟨f, hf⟩ ⟨M.theta i, M.theta_mem_biCentralizer i⟩ _
    (biHom_theta hf i), hz i hi, map_zero]

/-- A map of bimodules preserves the multiples of the first variable among the invariant
classes. -/
theorem blockMultiples_map_le :
    (blockMultiples M r).map (hochschildHom (outsideBlock n r) M N ⟨f, hf⟩) ≤
      blockMultiples N r := by
  rw [blockMultiples, Submodule.map_iSup]
  refine iSup_le fun i => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hi => ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine le_iSup₂ (f := fun (j : Fin n) (_ : j.val = 0) =>
    (blockInvariants N r).map (hochschildX N (outsideBlock n r) j)) i hi
    ⟨_, blockInvariants_map_le r hf ⟨z, hz, rfl⟩, ?_⟩
  exact (hochschildHom_hochschildEnd _ ⟨f, hf⟩ _ _ (hf.1 i) z).symm

/-- A map that commutes with the differentials commutes with the induced differentials. -/
theorem hochschildHom_hochschildDifferential (S : Finset (Fin n))
    (hd : ∀ m, f (M.d m) = N.d (f m)) (z : M.HochschildTotal S) :
    hochschildHom S M N ⟨f, hf⟩ (M.hochschildDifferential S z) =
      N.hochschildDifferential S (hochschildHom S M N ⟨f, hf⟩ z) :=
  hochschildHom_hochschildEnd S ⟨f, hf⟩ _ _ hd z

/-- A chain map of bidegree `(0, 0)` carries the cycles of the block to cycles. -/
theorem hochschildHom_mem_blockCycles (hf : IsBimodHom M N 0 0 f)
    (hd : ∀ m, f (M.d m) = N.d (f m)) {a j b : ℤ} {z : M.HochschildTotal (outsideBlock n r)}
    (hz : z ∈ blockCycles M r a j b) :
    hochschildHom (outsideBlock n r) M N ⟨f, hf.mem_biHom⟩ z ∈ blockCycles N r a j b := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  refine ⟨⟨?_, blockInvariants_map_le r hf.mem_biHom ⟨z, h2, rfl⟩⟩, ?_⟩
  · have h := hochschildHom_mem_hochschildPiece (outsideBlock n r) hf h1
    simpa using h
  · change N.hochschildDifferential _ (hochschildHom _ M N ⟨f, hf.mem_biHom⟩ z) ∈
      blockMultiples N r
    rw [← hochschildHom_hochschildDifferential hf.mem_biHom _ hd]
    exact blockMultiples_map_le r hf.mem_biHom ⟨_, h3, rfl⟩

/-- A chain map carries the boundaries of the block to boundaries. -/
theorem hochschildHom_mem_blockBoundaries (hd : ∀ m, f (M.d m) = N.d (f m))
    {z : M.HochschildTotal (outsideBlock n r)} (hz : z ∈ blockBoundaries M r) :
    hochschildHom (outsideBlock n r) M N ⟨f, hf⟩ z ∈ blockBoundaries N r := by
  obtain ⟨x, ⟨u, hu, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add, hochschildHom_hochschildDifferential hf _ hd]
  exact Submodule.add_mem_sup ⟨_, blockInvariants_map_le r hf ⟨u, hu, rfl⟩, rfl⟩
    (blockMultiples_map_le r hf ⟨y, hy, rfl⟩)

/-- The map that a chain map of bidegree `(0, 0)` induces on reduced block homology. -/
def reducedBlockMap (hf : IsBimodHom M N 0 0 f) (hd : ∀ m, f (M.d m) = N.d (f m)) (a j b : ℤ) :
    ReducedBlockHomology M r a j b →ₗ[k] ReducedBlockHomology N r a j b :=
  Submodule.mapQ _ _
    ((hochschildHom (outsideBlock n r) M N ⟨f, hf.mem_biHom⟩).restrict
      fun _ hz => hochschildHom_mem_blockCycles r hf hd hz)
    fun _ hz => hochschildHom_mem_blockBoundaries r hf.mem_biHom hd hz

/-- Homotopic composites act as the identity on reduced block homology. -/
theorem reducedBlockMap_reducedBlockMap {g : N.carrier →ₗ[k] M.carrier}
    (hf : IsBimodHom M N 0 0 f) (hd : ∀ m, f (M.d m) = N.d (f m)) (hg : IsBimodHom N M 0 0 g)
    (hd' : ∀ m, g (N.d m) = M.d (g m)) {h : M.carrier →ₗ[k] M.carrier}
    (hh : IsBimodHom M M 0 (-1) h) (hgf : ∀ m, g (f m) - m = M.d (h m) + h (M.d m)) (a j b : ℤ)
    (x : ReducedBlockHomology M r a j b) :
    reducedBlockMap r hg hd' a j b (reducedBlockMap r hf hd a j b x) = x := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  refine (Submodule.Quotient.eq _).mpr ?_
  let H : biHom M M := ⟨h, hh.mem_biHom⟩
  let D : biHom M M := ⟨M.d, mem_biHom_of_mem_biCentralizer (d_mem_biCentralizer M)⟩
  have hgf' : (⟨g ∘ₗ f, biHom_comp hg.mem_biHom hf.mem_biHom⟩ : biHom M M) -
      ⟨LinearMap.id, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩ =
        ⟨D.1 ∘ₗ H.1, biHom_comp D.2 H.2⟩ + ⟨H.1 ∘ₗ D.1, biHom_comp H.2 D.2⟩ :=
    Subtype.ext (LinearMap.ext hgf)
  have hz' := LinearMap.congr_fun (congrArg (hochschildHom (outsideBlock n r) M M) hgf') z
  rw [map_sub, map_add, hochschildHom_comp _ ⟨g, hg.mem_biHom⟩ ⟨f, hf.mem_biHom⟩,
    hochschildHom_comp _ D H, hochschildHom_comp _ H D, hochschildHom_id] at hz'
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.id_apply] at hz'
  change hochschildHom _ N M ⟨g, hg.mem_biHom⟩ (hochschildHom _ M N ⟨f, hf.mem_biHom⟩ z) - z ∈
    blockBoundaries M r
  rw [hz']
  refine Submodule.add_mem_sup ⟨_, blockInvariants_map_le r H.2 ⟨z, hz.1.2, rfl⟩,
    (LinearMap.congr_fun (hochschildHom_eq_hochschildEnd _ ⟨M.d, d_mem_biCentralizer M⟩) _).symm⟩
    (blockMultiples_map_le r H.2 ⟨_, hz.2, ?_⟩)
  exact congrArg _ (LinearMap.congr_fun
    (hochschildHom_eq_hochschildEnd _ ⟨M.d, d_mem_biCentralizer M⟩) z).symm

/-- A homotopy equivalence induces an isomorphism of reduced block homology in every
tridegree. -/
def reducedBlockHomologyEquiv (e : HtpyData M N) (a j b : ℤ) :
    ReducedBlockHomology M r a j b ≃ₗ[k] ReducedBlockHomology N r a j b :=
  LinearEquiv.ofLinearMap (reducedBlockMap r e.hf e.f_d a j b)
    (reducedBlockMap r e.hg e.g_d a j b)
    (LinearMap.ext fun x =>
      reducedBlockMap_reducedBlockMap r e.hg e.g_d e.hf e.f_d e.hh' e.fg a j b x)
    (LinearMap.ext fun x =>
      reducedBlockMap_reducedBlockMap r e.hf e.f_d e.hg e.g_d e.hh e.gf a j b x)

/-- The reduced coloured homology in every tridegree does not depend on the family of
symmetrizers. -/
theorem reducedBlockHomology_equiv_of_isSymmetrizerFamily
    {K K' : (l : ℕ) → BimoduleComplex ℚ l} (hK : IsSymmetrizerFamily K)
    (hK' : IsSymmetrizerFamily K') {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (colouredComplex K r w) r a j b ≃ₗ[ℚ]
      ReducedBlockHomology (colouredComplex K' r w) r a j b) := by
  obtain ⟨e⟩ := (HtpyEquiv.refl (rouquierEH ℚ (n * r) (cableWord r w))).tensor
    ((htpyEquiv_of_isSymmetrizerFamily hK hK' r hr).extendTo (Nat.le_mul_of_pos_left r hn))
  exact ⟨reducedBlockHomologyEquiv r e a j b⟩

end FoamCat
