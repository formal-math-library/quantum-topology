import Canon.Lemmas.HigherFusion.Ribbon.Bundles.RegionMaps

/-!
# Bundles with regions of `ℝ³` as fibres are constructible bundles

The bundles over the simplex whose fibres are regions of `ℝ³`, with the resolutions of their total
spaces, are constructible bundles, and their isomorphisms give isomorphisms of constructible
bundles.

## Main definitions

* `HigherFusion.Region.SimplexBundle.toConstructible`: the constructible bundle of such a bundle.
* `HigherFusion.Region.BundleChain.toConstructible`: the isomorphisms.
-/

open Set

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube)

variable {P : ParameterSpace} {a n : ℕ}

/-- A bundle whose fibres are regions of `ℝ³` as a constructible bundle: the unzips are the
resolutions, with the identity as framing. -/
def SimplexBundle.toConstructible (b : SimplexBundle P n)
    (h : ∀ j, (b.fibre j).IsBoundedManifold) : ConstructibleBundle P n where
  unzip j := unzipFamily (b.fibre j) (b.U j)
  link := b.link
  frame := b.frame
  isManifold j := (h j).isManifold_unzip (b.exists_isOpen j)
  isFibreBundle j := (h j).isFibreBundle_unzip (b.generic j)
  isFramedMap i j hij := (isFramedMap_unzip_iff (h j) (h i) (b.exists_isOpen j) (b.exists_isOpen i)
    ((isClosed_face i j).preimage continuous_snd) (b.isFramedMap i j hij).exists_isOpen).1
      (b.isFramedMap i j hij)
  refl j w hw := b.refl j w hw.2
  trans i j k hij hjk w hw := b.trans i j k hij hjk w hw.2

/-- The isomorphisms of such bundles as isomorphisms of constructible bundles. -/
def BundleChain.toConstructible (c : BundleChain P a n)
    (h : ∀ d j, ((c.bundle d).fibre j).IsBoundedManifold) : ConstructibleBundle.Chain P a n where
  bundle d := (c.bundle d).toConstructible (h d)
  iso := c.iso
  isoFrame := c.isoFrame
  isFramedMap d e j := (isFramedMap_unzip_iff_id (h d j) (h e j) ((c.bundle d).exists_isOpen j)
    ((c.bundle e).exists_isOpen j)).1 (c.isFramedMap d e j)
  refl d j w hw := c.refl d j w hw.2
  trans d e f j w hw := c.trans d e f j w hw.2
  link d e i j hij w hw := c.link d e i j hij w hw.2

end HigherFusion.Region

end
